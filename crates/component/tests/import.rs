//! `import!` and `#[modport]`, over the description in `veryl.types.json`
//! next to this crate's `Cargo.toml`.

use veryl_component::bnum::types::{I256, U256};
use veryl_component::testing::{MockSim, RefDir};
use veryl_component::{
    Enum, FixedWidth, InputOnly, InputPort, InputVariable, Modport, ModportRef, OutputPort,
    OutputVariable, Packed, Result, SimCtx, Value, bnum, component_impl, import, modport,
};

import!(test_pkg);
import!(test_if, use(test_pkg = crate::test_pkg));

use test_pkg::{BusConfig, Mode};

fn config() -> BusConfig {
    BusConfig {
        mode: Mode::Busy,
        regs: 0xa5,
        nibbles: [0x1, 0x2, 0x3],
        delta: -2,
        wide_value: (1 << 69) | 0x55,
    }
}

#[test]
fn constants_and_aliases() {
    assert_eq!(test_pkg::REGS, 8u32);
    assert_eq!(test_pkg::NEG_VALUE, -2i8);
    // Wider than 128 bits, `bnum`'s constants.
    assert_eq!(test_pkg::WIDE_VALUE, bnum_value());
    assert_eq!(test_pkg::WIDE_NEG, I256::try_from(-3i64).unwrap());
    let enable: bool = test_pkg::ENABLE;
    assert!(enable);
    assert_eq!(test_pkg::BUS_NAME, "bus \"vip\"");
    assert_eq!(test_pkg::DEFAULT_MODE, Mode::Busy);
    assert_eq!(
        test_pkg::DEFAULT_CONFIG,
        BusConfig {
            mode: Mode::Idle,
            regs: 16,
            nibbles: [1, 2, 3],
            delta: -1,
            wide_value: 5,
        }
    );
    let word: test_pkg::Word = 0xffff;
    assert_eq!(word, u16::MAX);
    // An integer wider than 128 bits is `bnum`'s, its width rounded up to a
    // power of two, and beyond `U8192` to a multiple of 64.
    let _: test_pkg::WideWord = U256::MAX;
    let _: test_pkg::WideDelta = I256::MIN;
    let _: test_pkg::HugeWord = bnum::Uint::<1032>::MAX;
}

#[test]
fn enum_conversion() {
    assert_eq!(<Mode as FixedWidth>::WIDTH, 2);
    // The variants carry Veryl's values.
    assert_eq!(Mode::Idle as u8, 1);
    assert_eq!(Mode::Busy as u8, 2);
    // No variant is 0: the first is the default.
    assert_eq!(Mode::default(), Mode::Idle);
    assert_eq!(
        Mode::from_value(&Value::from_u64(2, 2)).unwrap(),
        Mode::Busy
    );
    let err = Mode::from_value(&Value::from_u64(3, 2)).unwrap_err();
    assert!(err.to_string().contains("3 is no value of enum `Mode`"));
    assert_eq!(Value::from(Mode::Idle), Value::from_u64(1, 2));
    // `TryFrom` goes by the value, not by its width.
    assert_eq!(Mode::try_from(&Value::from_u64(2, 32)).unwrap(), Mode::Busy);
    let err = Mode::try_from(&Value::from_u64(3, 32)).unwrap_err();
    assert!(err.to_string().contains("3 is no value of enum `Mode`"));
    assert!(Mode::try_from(&Value::from_u64(6, 32)).is_err());
    // The variants are listed with their values, in declaration order.
    assert_eq!(Mode::VARIANTS, &[(Mode::Idle, 1), (Mode::Busy, 2)]);
    fn values<T: Enum>() -> Vec<u128> {
        T::VARIANTS.iter().map(|(_, v)| *v).collect()
    }
    assert_eq!(values::<Mode>(), [1, 2]);
}

#[test]
fn struct_layout() {
    assert_eq!(<BusConfig as FixedWidth>::WIDTH, 96);
    let value = Value::from(config());
    assert_eq!(value.width(), 96);
    // The first field is the most significant.
    let words = value.as_slice();
    assert_eq!(words[1] >> 30, 0b10); // mode
    assert_eq!((words[1] >> 22) & 0xff, 0xa5); // regs
    // nibbles: `nibbles[0]` is the least significant.
    assert_eq!((words[1] >> 10) & 0xfff, 0x321);
    assert_eq!((words[1] >> 6) & 0xf, 0b1110); // delta
    assert_eq!(BusConfig::from_value(&value).unwrap(), config());
    assert_eq!(BusConfig::try_from(&value).unwrap(), config());
    let wide = Value::from_bits(words.into(), Default::default(), 160);
    assert_eq!(BusConfig::try_from(&wide).unwrap(), config());

    // An invalid enum value names the field.
    let mut words = value.as_slice().to_vec();
    words[1] |= 0b11 << 30;
    let value = Value::from_bits(words.into(), Default::default(), 96);
    let err = format!("{:#}", BusConfig::from_value(&value).unwrap_err());
    assert!(err.contains("field `mode` of struct `BusConfig`"), "{err}");

    assert!(BusConfig::from_value(&Value::from_u64(0, 95)).is_err());
}

#[test]
fn default_struct() {
    let x = BusConfig::default();
    assert_eq!(x.mode, Mode::Idle);
    assert_eq!(x.nibbles, [0; 3]);
    fn copy<T: Copy>() {}
    copy::<BusConfig>();
}

/// A hand-written modport, binding a member under another name.
#[modport]
struct Watch {
    #[input(name = "ready")]
    accepted: bool,
    #[input(name = "dataOut")]
    data: u8,
}

fn input_only<T: InputOnly>() {}

#[derive(veryl_component::Component, Default)]
struct Driver {
    bus: Option<test_if::Master>,
    watch: Option<Watch>,
    config: Option<BusConfig>,
    seen: Vec<(bool, u8, bool, u8)>,
}

#[component_impl]
impl Driver {
    fn set_bus(&mut self, _ctx: &mut SimCtx, bus: ModportRef) -> Result<()> {
        self.bus = Some(test_if::Master::bind(&bus)?);
        self.watch = Some(Watch::bind(&bus)?);
        Ok(())
    }

    fn set_config(&mut self, _ctx: &mut SimCtx, cfg: BusConfig) -> Result<()> {
        self.config = Some(cfg);
        Ok(())
    }

    fn step(&mut self, ctx: &mut SimCtx) -> Result<()> {
        let bus = self.bus.as_mut().unwrap();
        bus.load(ctx)?;
        let watch = self.watch.as_mut().unwrap();
        watch.load(ctx)?;
        self.seen
            .push((bus.ready, bus.data_out, watch.accepted, watch.data));
        bus.valid = true;
        bus.cfg = self.config.unwrap_or_default();
        bus.store(ctx);
        Ok(())
    }

    /// Drives `valid` low and reads `ready`, one member at a time.
    fn idle(&mut self, ctx: &mut SimCtx) -> Result<bool> {
        let bus = self.bus.as_mut().unwrap();
        bus.valid = false;
        bus.force_valid(ctx);
        bus.load_ready(ctx)?;
        Ok(bus.ready)
    }
}

#[test]
fn modport_reads_and_drives() {
    input_only::<Watch>();
    input_only::<test_if::Monitor>();

    let mut sim = MockSim::new();
    let mut driver = sim.build::<Driver>().unwrap();
    let bus = sim.modport_ref(
        "u_if",
        "test_if",
        "master",
        &[
            ("clk", RefDir::Clock, &[]),
            ("valid", RefDir::Output, &[1]),
            ("cfg", RefDir::Output, &[96]),
            ("ready", RefDir::Input, &[1]),
            ("dataOut", RefDir::Input, &[8]),
        ],
    );
    sim.call_with_refs(&mut driver, "set_bus", &[bus]).unwrap();
    sim.call(&mut driver, "set_config", &[Value::from(config())])
        .unwrap();

    sim.set("u_if.ready", 1u64);
    sim.set("u_if.dataOut", 0x5au64);
    sim.call(&mut driver, "step", &[]).unwrap();
    assert_eq!(driver.seen, vec![(true, 0x5a, true, 0x5a)]);
    assert_eq!(sim.get("u_if.valid").as_u64().unwrap(), 1);
    assert_eq!(
        BusConfig::from_value(&sim.get("u_if.cfg")).unwrap(),
        config()
    );

    sim.set("u_if.ready", 0u64);
    let ready = sim.call(&mut driver, "idle", &[]).unwrap();
    assert!(!ready.as_bool());
    assert_eq!(sim.get("u_if.valid").as_u64().unwrap(), 0);
}

#[test]
fn modport_rejects_a_member_too_wide() {
    let mut sim = MockSim::new();
    let mut driver = sim.build::<Driver>().unwrap();
    let bus = sim.modport_ref(
        "u_if",
        "test_if",
        "master",
        &[
            ("valid", RefDir::Output, &[1]),
            ("cfg", RefDir::Output, &[96]),
            ("ready", RefDir::Input, &[1]),
            ("dataOut", RefDir::Input, &[9]),
        ],
    );
    let err = sim
        .call_with_refs(&mut driver, "set_bus", &[bus])
        .unwrap_err();
    assert!(err.to_string().contains("u_if.dataOut"), "{err}");
}

const WIDE: u128 = (1 << 99) | 0x1234_5678_9abc_def0_1122;

fn bnum_value() -> U256 {
    U256::from_str_radix("123456789abcdef0112233445566778899aabbccddeeff00", 16).unwrap()
}

/// Reads and drives variables of primitive types and an enum directly.
#[derive(veryl_component::Component, Default)]
struct Typed {}

#[component_impl]
impl Typed {
    fn read_signed(&mut self, ctx: &mut SimCtx, port: InputPort) -> Result<i64> {
        Ok(i64::from(InputVariable::<i8>::bind(port, "s")?.read(ctx)?))
    }

    fn check_wide(&mut self, ctx: &mut SimCtx, port: InputPort) -> Result<bool> {
        Ok(InputVariable::<u128>::bind(port, "w")?.read(ctx)? == WIDE)
    }

    fn drive_wide(&mut self, ctx: &mut SimCtx, port: OutputPort) -> Result<()> {
        OutputVariable::<u128>::bind(port, "w")?.store(ctx, &WIDE);
        Ok(())
    }

    fn check_bnum(&mut self, ctx: &mut SimCtx, port: InputPort) -> Result<bool> {
        Ok(InputVariable::<U256>::bind(port, "b")?.read(ctx)? == bnum_value())
    }

    fn drive_bnum(&mut self, ctx: &mut SimCtx, port: OutputPort) -> Result<()> {
        OutputVariable::<U256>::bind(port, "b")?.store(ctx, &bnum_value());
        Ok(())
    }

    fn read_bnum_signed(&mut self, ctx: &mut SimCtx, port: InputPort) -> Result<i64> {
        let value = InputVariable::<I256>::bind(port, "s")?.read(ctx)?;
        Ok(i64::try_from(value)?)
    }

    fn read_mode(&mut self, ctx: &mut SimCtx, port: InputPort) -> Result<u8> {
        Ok(InputVariable::<Mode>::bind(port, "m")?.read(ctx)? as u8)
    }
}

#[test]
fn variables_of_primitives_and_enums() {
    let mut sim = MockSim::new();
    let mut typed = sim.build::<Typed>().unwrap();

    // A signed variable extends its top bit.
    let s = sim.signal_ref("s", false, &[4]);
    sim.set("s", Value::from_u64(0b1110, 4));
    let ret = sim.call_with_refs(&mut typed, "read_signed", &[s]).unwrap();
    assert_eq!(ret.as_i64().unwrap(), -2);

    // 128 bits through two words, both ways.
    let w = sim.signal_ref("w_in", false, &[100]);
    let words = [WIDE as u64, (WIDE >> 64) as u64];
    sim.set(
        "w_in",
        Value::from_bits(words.into(), Default::default(), 100),
    );
    let ret = sim.call_with_refs(&mut typed, "check_wide", &[w]).unwrap();
    assert!(ret.as_bool());
    let w = sim.signal_ref("w_out", true, &[100]);
    sim.call_with_refs(&mut typed, "drive_wide", &[w]).unwrap();
    assert_eq!(u128::from_value(&sim.get("w_out")).unwrap(), WIDE);

    // `bnum`'s integers straight through the port's words, both ways.
    let b = sim.signal_ref("b_in", false, &[200]);
    sim.set("b_in", bnum_value().to_value(200));
    let ret = sim.call_with_refs(&mut typed, "check_bnum", &[b]).unwrap();
    assert!(ret.as_bool());
    let b = sim.signal_ref("b_out", true, &[200]);
    sim.call_with_refs(&mut typed, "drive_bnum", &[b]).unwrap();
    assert_eq!(U256::from_value(&sim.get("b_out")).unwrap(), bnum_value());
    let s = sim.signal_ref("bs", false, &[130]);
    sim.set("bs", I256::try_from(-3i64).unwrap().to_value(130));
    let ret = sim
        .call_with_refs(&mut typed, "read_bnum_signed", &[s])
        .unwrap();
    assert_eq!(ret.as_i64().unwrap(), -3);

    // An enum reads through its repr; a value of no variant fails.
    let m = sim.signal_ref("m", false, &[2]);
    sim.set("m", Value::from_u64(2, 2));
    let ret = sim
        .call_with_refs(&mut typed, "read_mode", std::slice::from_ref(&m))
        .unwrap();
    assert_eq!(ret.as_u64().unwrap(), Mode::Busy as u64);
    sim.set("m", Value::from_u64(3, 2));
    let err = sim
        .call_with_refs(&mut typed, "read_mode", &[m])
        .unwrap_err();
    assert!(err.to_string().contains("3 is no value of enum `Mode`"));
}

#[test]
fn four_state_variables_read_xz_as_zero() {
    let mut sim = MockSim::new().four_state(true);
    let mut typed = sim.build::<Typed>().unwrap();
    let s = sim.signal_ref("s", false, &[4]);
    // Bits 0 (Z) and 2 (X) read as 0: 0b1010 as 4 bits is -6.
    sim.set(
        "s",
        Value::from_bits(
            smallvec::SmallVec::from_slice(&[0b1011]),
            smallvec::SmallVec::from_slice(&[0b0101]),
            4,
        ),
    );
    let ret = sim.call_with_refs(&mut typed, "read_signed", &[s]).unwrap();
    assert_eq!(ret.as_i64().unwrap(), -6);

    // So do they of `bnum`'s integers, read through a copy.
    let s = sim.signal_ref("bs", false, &[130]);
    sim.set(
        "bs",
        Value::from_bits(
            smallvec::SmallVec::from_slice(&[u64::MAX, u64::MAX, 0b11]),
            smallvec::SmallVec::from_slice(&[0b0101, 0, 0]),
            130,
        ),
    );
    let ret = sim
        .call_with_refs(&mut typed, "read_bnum_signed", &[s])
        .unwrap();
    assert_eq!(ret.as_i64().unwrap(), -6);
}
