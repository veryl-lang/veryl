//! Functions of the program that generated code calls.

/// Declares one. On x86-64 generated code calls by the System V convention
/// everywhere, which Windows' own is not.
macro_rules! helper_fn {
    ($(#[$m:meta])* $v:vis unsafe fn $($rest:tt)*) => {
        $crate::helper::helper_fn!(@ [$(#[$m])*] [$v] [unsafe] $($rest)*);
    };
    ($(#[$m:meta])* $v:vis fn $($rest:tt)*) => {
        $crate::helper::helper_fn!(@ [$(#[$m])*] [$v] [] $($rest)*);
    };
    (@ [$($m:tt)*] [$v:vis] [$($u:tt)*] $name:ident($($arg:ident: $ty:ty),* $(,)?) $(-> $r:ty)? $body:block) => {
        $($m)*
        #[cfg(not(all(windows, target_arch = "x86_64")))]
        $v $($u)* extern "C" fn $name($($arg: $ty),*) $(-> $r)? $body

        $($m)*
        #[cfg(all(windows, target_arch = "x86_64"))]
        $v $($u)* extern "sysv64" fn $name($($arg: $ty),*) $(-> $r)? {
            // A function of that convention that calls none keeps values
            // below the stack pointer, where Windows may write.
            #[inline(never)]
            $($u)* extern "C" fn own($($arg: $ty),*) $(-> $r)? $body
            #[allow(unused_unsafe)]
            unsafe { own($($arg),*) }
        }
    };
}
pub(crate) use helper_fn;
