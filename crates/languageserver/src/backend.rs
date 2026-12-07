use std::str::FromStr;
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, Ordering};

use crate::server::{
    Capability, MsgFromServer, MsgToServer, Server, ServerConfigItem, semantic_legend,
};
use async_channel::{Receiver, Sender, unbounded};
use serde_json::Value;
use tower_lsp_server::jsonrpc::Result;
use tower_lsp_server::ls_types::Uri as Url;
use tower_lsp_server::ls_types::*;
use tower_lsp_server::{Client, LanguageServer};

const COMPLETION_TRIGGER: &[&str] = &["<", ">", "=", "!", "."];

#[derive(Debug)]
pub struct Backend {
    client: Client,
    rcv: Receiver<MsgFromServer>,
    snd: Sender<MsgToServer>,
    register_file_watcher: AtomicBool,
    workspace_roots: Mutex<Vec<Url>>,
}

impl Backend {
    pub fn new(client: Client) -> Self {
        let (tx_from, rx_from) = unbounded();
        let (tx_to, rx_to) = unbounded();
        let mut server = Server::new(client.clone(), rx_to, tx_from);

        let builder = std::thread::Builder::new().stack_size(16 * 1024 * 1024);
        let _ = builder.spawn(move || server.serve());

        Self {
            client,
            rcv: rx_from,
            snd: tx_to,
            register_file_watcher: AtomicBool::new(false),
            workspace_roots: Mutex::new(Vec::new()),
        }
    }

    async fn send(&self, msg: MsgToServer) {
        if let Err(x) = self.snd.send(msg).await {
            self.client.log_message(MessageType::ERROR, x).await;
        }
    }

    async fn recv(&self) -> Option<MsgFromServer> {
        match self.rcv.recv().await {
            Ok(x) => Some(x),
            Err(x) => {
                self.client.log_message(MessageType::ERROR, x).await;
                None
            }
        }
    }
}

impl LanguageServer for Backend {
    async fn initialize(&self, params: InitializeParams) -> Result<InitializeResult> {
        let register_file_watcher = params
            .capabilities
            .workspace
            .as_ref()
            .and_then(|workspace| workspace.did_change_watched_files.as_ref())
            .and_then(|files| files.dynamic_registration)
            .unwrap_or(false);
        self.register_file_watcher
            .store(register_file_watcher, Ordering::Relaxed);
        let roots: Vec<Url> = params
            .workspace_folders
            .as_ref()
            .map(|folders| folders.iter().map(|f| f.uri.clone()).collect())
            .unwrap_or_default();
        if let Ok(mut guard) = self.workspace_roots.lock() {
            *guard = roots;
        }
        let capability: Capability = params.capabilities.into();
        self.send(MsgToServer::Initialize { capability }).await;

        Ok(InitializeResult {
            capabilities: ServerCapabilities {
                text_document_sync: Some(TextDocumentSyncCapability::Options(
                    TextDocumentSyncOptions {
                        open_close: Some(true),
                        change: Some(TextDocumentSyncKind::FULL),
                        ..Default::default()
                    },
                )),
                workspace: Some(WorkspaceServerCapabilities {
                    workspace_folders: Some(WorkspaceFoldersServerCapabilities {
                        supported: Some(true),
                        change_notifications: Some(OneOf::Left(true)),
                    }),
                    file_operations: Some(WorkspaceFileOperationsServerCapabilities {
                        did_create: None,
                        will_create: None,
                        did_rename: Some(FileOperationRegistrationOptions {
                            filters: vec![FileOperationFilter {
                                scheme: Some("file".to_string()),
                                pattern: FileOperationPattern {
                                    glob: "**/*.veryl".to_string(),
                                    matches: Some(FileOperationPatternKind::File),
                                    options: None,
                                },
                            }],
                        }),
                        will_rename: None,
                        did_delete: None,
                        will_delete: Some(FileOperationRegistrationOptions {
                            filters: vec![FileOperationFilter {
                                scheme: Some("file".to_string()),
                                pattern: FileOperationPattern {
                                    glob: "**/*.veryl".to_string(),
                                    matches: Some(FileOperationPatternKind::File),
                                    options: None,
                                },
                            }],
                        }),
                    }),
                }),
                definition_provider: Some(OneOf::Left(true)),
                document_formatting_provider: Some(OneOf::Left(true)),
                workspace_symbol_provider: Some(OneOf::Left(true)),
                hover_provider: Some(HoverProviderCapability::Simple(true)),
                references_provider: Some(OneOf::Left(true)),
                semantic_tokens_provider: Some(
                    SemanticTokensServerCapabilities::SemanticTokensOptions(
                        SemanticTokensOptions {
                            work_done_progress_options: WorkDoneProgressOptions {
                                work_done_progress: Some(false),
                            },
                            legend: SemanticTokensLegend {
                                token_types: semantic_legend::get_token_types(),
                                token_modifiers: semantic_legend::get_token_modifiers(),
                            },
                            range: Some(false),
                            full: Some(SemanticTokensFullOptions::Delta { delta: Some(false) }),
                        },
                    ),
                ),
                completion_provider: Some(CompletionOptions {
                    resolve_provider: Some(false),
                    trigger_characters: Some(
                        COMPLETION_TRIGGER.iter().map(|x| x.to_string()).collect(),
                    ),
                    all_commit_characters: None,
                    work_done_progress_options: WorkDoneProgressOptions::default(),
                    completion_item: None,
                }),
                ..ServerCapabilities::default()
            },
            server_info: Some(ServerInfo {
                name: String::from("veryl-ls"),
                version: Some(String::from(env!("CARGO_PKG_VERSION"))),
            }),
            offset_encoding: None,
        })
    }

    async fn initialized(&self, _: InitializedParams) {
        self.client
            .log_message(MessageType::INFO, "server initialized!")
            .await;
        let roots = self
            .workspace_roots
            .lock()
            .map(|mut guard| std::mem::take(&mut *guard))
            .unwrap_or_default();
        if !roots.is_empty() {
            self.send(MsgToServer::PreloadWorkspace(roots)).await;
        }
        if self.register_file_watcher.load(Ordering::Relaxed) {
            let options = DidChangeWatchedFilesRegistrationOptions {
                watchers: vec![FileSystemWatcher {
                    glob_pattern: GlobPattern::String("**/*.veryl".into()),
                    kind: None,
                }],
            };
            let _ = self
                .client
                .register_capability(vec![Registration {
                    id: "veryl-source-files".into(),
                    method: "workspace/didChangeWatchedFiles".into(),
                    register_options: Some(serde_json::to_value(options).unwrap()),
                }])
                .await;
        }
    }

    async fn did_open(&self, params: DidOpenTextDocumentParams) {
        self.client.log_message(MessageType::INFO, "did_open").await;

        let url = params.text_document.uri;
        let text = params.text_document.text;
        let version = params.text_document.version;

        self.send(MsgToServer::DidOpen { url, text, version }).await;
    }

    async fn did_change(&self, mut params: DidChangeTextDocumentParams) {
        let url = params.text_document.uri;
        let text = std::mem::take(&mut params.content_changes[0].text);
        let version = params.text_document.version;

        self.send(MsgToServer::DidChange { url, text, version })
            .await;
    }

    async fn did_close(&self, params: DidCloseTextDocumentParams) {
        self.send(MsgToServer::DidClose {
            url: params.text_document.uri,
        })
        .await;
    }

    async fn did_change_watched_files(&self, params: DidChangeWatchedFilesParams) {
        let urls = params
            .changes
            .into_iter()
            .map(|change| change.uri)
            .collect();
        self.send(MsgToServer::DiskSourcesChanged(urls)).await;
    }

    async fn did_change_configuration(&self, params: DidChangeConfigurationParams) {
        if let Value::Object(x) = params.settings
            && let Some(x) = x.get("veryl-ls")
            && let Some(Value::Bool(x)) = x.get("useOperatorCompletion")
        {
            let x = ServerConfigItem::UseOperatorCompletion(*x);
            self.send(MsgToServer::DidChangeConfiguration(x)).await;
        }
    }

    async fn did_rename_files(&self, params: RenameFilesParams) {
        let urls = params
            .files
            .into_iter()
            .flat_map(|file| [file.old_uri, file.new_uri])
            .filter_map(|uri| Url::from_str(&uri).ok())
            .collect();
        self.send(MsgToServer::DiskSourcesChanged(urls)).await;
    }

    async fn will_delete_files(&self, params: DeleteFilesParams) -> Result<Option<WorkspaceEdit>> {
        self.client
            .log_message(MessageType::INFO, "will_delete_files")
            .await;

        for file in params.files {
            if let Ok(url) = Url::from_str(file.uri.as_str()) {
                self.send(MsgToServer::WillDeleteFile { url }).await;
            }
        }
        Ok(None)
    }

    async fn completion(&self, params: CompletionParams) -> Result<Option<CompletionResponse>> {
        let url = params.text_document_position.text_document.uri;
        let line = params.text_document_position.position.line as usize + 1;
        let column = params.text_document_position.position.character as usize + 1;
        let context = params.context;

        self.send(MsgToServer::Completion {
            url,
            line,
            column,
            context,
        })
        .await;

        // Dispose unexpected messages
        while let Some(x) = self.recv().await {
            if let MsgFromServer::Completion(x) = x {
                return Ok(x);
            }
        }
        Ok(None)
    }

    async fn goto_definition(
        &self,
        params: GotoDefinitionParams,
    ) -> Result<Option<GotoDefinitionResponse>> {
        let url = params.text_document_position_params.text_document.uri;
        let line = params.text_document_position_params.position.line as usize + 1;
        let column = params.text_document_position_params.position.character as usize + 1;

        self.send(MsgToServer::GotoDefinition { url, line, column })
            .await;

        // Dispose unexpected messages
        while let Some(x) = self.recv().await {
            if let MsgFromServer::GotoDefinition(x) = x {
                if let Some(x) = x {
                    return Ok(Some(GotoDefinitionResponse::Scalar(x)));
                } else {
                    return Ok(None);
                }
            }
        }
        Ok(None)
    }

    async fn symbol(
        &self,
        params: WorkspaceSymbolParams,
    ) -> Result<Option<WorkspaceSymbolResponse>> {
        let query = params.query;

        self.send(MsgToServer::Symbol { query }).await;

        // Dispose unexpected messages
        while let Some(x) = self.recv().await {
            if let MsgFromServer::Symbol(x) = x {
                let ret = WorkspaceSymbolResponse::Flat(x);
                return Ok(Some(ret));
            }
        }
        Ok(None)
    }

    async fn hover(&self, params: HoverParams) -> Result<Option<Hover>> {
        let url = params.text_document_position_params.text_document.uri;
        let line = params.text_document_position_params.position.line as usize + 1;
        let column = params.text_document_position_params.position.character as usize + 1;

        self.send(MsgToServer::Hover { url, line, column }).await;

        // Dispose unexpected messages
        while let Some(x) = self.recv().await {
            if let MsgFromServer::Hover(x) = x {
                return Ok(x);
            }
        }
        Ok(None)
    }

    async fn references(&self, params: ReferenceParams) -> Result<Option<Vec<Location>>> {
        let url = params.text_document_position.text_document.uri;
        let line = params.text_document_position.position.line as usize + 1;
        let column = params.text_document_position.position.character as usize + 1;

        self.send(MsgToServer::References { url, line, column })
            .await;

        // Dispose unexpected messages
        while let Some(x) = self.recv().await {
            if let MsgFromServer::References(x) = x {
                return Ok(Some(x));
            }
        }
        Ok(None)
    }

    async fn semantic_tokens_full(
        &self,
        params: SemanticTokensParams,
    ) -> Result<Option<SemanticTokensResult>> {
        let url = params.text_document.uri;

        self.send(MsgToServer::SemanticTokens { url }).await;

        // Dispose unexpected messages
        while let Some(x) = self.recv().await {
            if let MsgFromServer::SemanticTokens(x) = x {
                return Ok(x);
            }
        }
        Ok(None)
    }

    async fn formatting(&self, params: DocumentFormattingParams) -> Result<Option<Vec<TextEdit>>> {
        let url = params.text_document.uri;

        self.send(MsgToServer::Formatting { url }).await;

        // Dispose unexpected messages
        while let Some(x) = self.recv().await {
            if let MsgFromServer::Formatting(x) = x {
                return Ok(x);
            }
        }
        Ok(None)
    }

    async fn shutdown(&self) -> Result<()> {
        Ok(())
    }
}
