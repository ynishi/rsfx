//! The values of the `cfg` options on the targets built into rustc.
//!
//! `just targets` writes the table from the rustc that `rust-toolchain.toml` names, and
//! `tests/targets.rs` compares the two. Targets with the same values appear once; the trailing
//! comment names that target. Options that compiler flags change (`target_feature`, `panic`) are
//! not included.

/// The `cfg` options of one target.
pub struct Target {
    os: &'static str,
    families: &'static [&'static str],
    arch: &'static str,
    env: &'static str,
    vendor: &'static str,
    abi: &'static str,
    endian: &'static str,
    width: &'static str,
    atomics: &'static [&'static str],
}

impl Target {
    /// Whether `key = "value"`, or `key` alone, is set on the target.
    pub fn has(&self, key: &str, value: Option<&str>) -> bool {
        let Some(value) = value else {
            return matches!(key, "unix" | "windows") && self.families.contains(&key);
        };
        match key {
            "target_os" => self.os == value,
            "target_family" => self.families.contains(&value),
            "target_arch" => self.arch == value,
            "target_env" => self.env == value,
            "target_vendor" => self.vendor == value,
            "target_abi" => self.abi == value,
            "target_endian" => self.endian == value,
            "target_pointer_width" => self.width == value,
            "target_has_atomic" => self.atomics.contains(&value),
            _ => false,
        }
    }
}

#[rustfmt::skip]
pub const TARGETS: &[Target] = &[
    Target { os: "linux", families: &["unix"], arch: "x86_64", env: "gnu", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // x86_64-unknown-linux-gnu
    Target { os: "macos", families: &["unix"], arch: "aarch64", env: "", vendor: "apple", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // aarch64-apple-darwin
    Target { os: "windows", families: &["windows"], arch: "x86_64", env: "msvc", vendor: "pc", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // x86_64-pc-windows-msvc
    Target { os: "unknown", families: &["wasm"], arch: "wasm32", env: "", vendor: "unknown", abi: "", endian: "little", width: "32", atomics: &["8", "16", "32", "64", "ptr"] }, // wasm32-unknown-unknown
    Target { os: "ios", families: &["unix"], arch: "aarch64", env: "", vendor: "apple", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // aarch64-apple-ios
    Target { os: "ios", families: &["unix"], arch: "aarch64", env: "macabi", vendor: "apple", abi: "macabi", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // aarch64-apple-ios-macabi
    Target { os: "ios", families: &["unix"], arch: "aarch64", env: "sim", vendor: "apple", abi: "sim", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // aarch64-apple-ios-sim
    Target { os: "tvos", families: &["unix"], arch: "aarch64", env: "", vendor: "apple", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // aarch64-apple-tvos
    Target { os: "tvos", families: &["unix"], arch: "aarch64", env: "sim", vendor: "apple", abi: "sim", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // aarch64-apple-tvos-sim
    Target { os: "visionos", families: &["unix"], arch: "aarch64", env: "", vendor: "apple", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // aarch64-apple-visionos
    Target { os: "visionos", families: &["unix"], arch: "aarch64", env: "sim", vendor: "apple", abi: "sim", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // aarch64-apple-visionos-sim
    Target { os: "watchos", families: &["unix"], arch: "aarch64", env: "", vendor: "apple", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // aarch64-apple-watchos
    Target { os: "watchos", families: &["unix"], arch: "aarch64", env: "sim", vendor: "apple", abi: "sim", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // aarch64-apple-watchos-sim
    Target { os: "solid_asp3", families: &[], arch: "aarch64", env: "", vendor: "kmc", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // aarch64-kmc-solid_asp3
    Target { os: "android", families: &["unix"], arch: "aarch64", env: "", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // aarch64-linux-android
    Target { os: "horizon", families: &[], arch: "aarch64", env: "", vendor: "nintendo", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // aarch64-nintendo-switch-freestanding
    Target { os: "windows", families: &["windows"], arch: "aarch64", env: "gnu", vendor: "pc", abi: "llvm", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // aarch64-pc-windows-gnullvm
    Target { os: "windows", families: &["windows"], arch: "aarch64", env: "msvc", vendor: "pc", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // aarch64-pc-windows-msvc
    Target { os: "freebsd", families: &["unix"], arch: "aarch64", env: "", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // aarch64-unknown-freebsd
    Target { os: "fuchsia", families: &["unix"], arch: "aarch64", env: "", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // aarch64-unknown-fuchsia
    Target { os: "helenos", families: &[], arch: "aarch64", env: "", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // aarch64-unknown-helenos
    Target { os: "hermit", families: &[], arch: "aarch64", env: "", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // aarch64-unknown-hermit
    Target { os: "illumos", families: &["unix"], arch: "aarch64", env: "", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // aarch64-unknown-illumos
    Target { os: "linux", families: &["unix"], arch: "aarch64", env: "gnu", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // aarch64-unknown-linux-gnu
    Target { os: "linux", families: &["unix"], arch: "aarch64", env: "gnu", vendor: "unknown", abi: "ilp32", endian: "little", width: "32", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // aarch64-unknown-linux-gnu_ilp32
    Target { os: "linux", families: &["unix"], arch: "aarch64", env: "musl", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // aarch64-unknown-linux-musl
    Target { os: "linux", families: &["unix"], arch: "aarch64", env: "ohos", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // aarch64-unknown-linux-ohos
    Target { os: "managarm", families: &["unix"], arch: "aarch64", env: "mlibc", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // aarch64-unknown-managarm-mlibc
    Target { os: "netbsd", families: &["unix"], arch: "aarch64", env: "", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // aarch64-unknown-netbsd
    Target { os: "none", families: &[], arch: "aarch64", env: "", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // aarch64-unknown-none
    Target { os: "none", families: &[], arch: "aarch64", env: "", vendor: "unknown", abi: "softfloat", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // aarch64-unknown-none-softfloat
    Target { os: "nto", families: &["unix"], arch: "aarch64", env: "nto70", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // aarch64-unknown-nto-qnx700
    Target { os: "nto", families: &["unix"], arch: "aarch64", env: "nto71", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // aarch64-unknown-nto-qnx710
    Target { os: "nto", families: &["unix"], arch: "aarch64", env: "nto71_iosock", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // aarch64-unknown-nto-qnx710_iosock
    Target { os: "nto", families: &["unix"], arch: "aarch64", env: "nto80", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // aarch64-unknown-nto-qnx800
    Target { os: "nuttx", families: &["unix"], arch: "aarch64", env: "", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // aarch64-unknown-nuttx
    Target { os: "openbsd", families: &["unix"], arch: "aarch64", env: "", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // aarch64-unknown-openbsd
    Target { os: "redox", families: &["unix"], arch: "aarch64", env: "relibc", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // aarch64-unknown-redox
    Target { os: "teeos", families: &[], arch: "aarch64", env: "", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // aarch64-unknown-teeos
    Target { os: "trusty", families: &[], arch: "aarch64", env: "", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // aarch64-unknown-trusty
    Target { os: "uefi", families: &[], arch: "aarch64", env: "", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // aarch64-unknown-uefi
    Target { os: "windows", families: &["windows"], arch: "aarch64", env: "msvc", vendor: "uwp", abi: "uwp", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // aarch64-uwp-windows-msvc
    Target { os: "vxworks", families: &["unix"], arch: "aarch64", env: "gnu", vendor: "wrs", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // aarch64-wrs-vxworks
    Target { os: "hermit", families: &[], arch: "aarch64", env: "", vendor: "unknown", abi: "", endian: "big", width: "64", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // aarch64_be-unknown-hermit
    Target { os: "linux", families: &["unix"], arch: "aarch64", env: "gnu", vendor: "unknown", abi: "", endian: "big", width: "64", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // aarch64_be-unknown-linux-gnu
    Target { os: "linux", families: &["unix"], arch: "aarch64", env: "gnu", vendor: "unknown", abi: "ilp32", endian: "big", width: "32", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // aarch64_be-unknown-linux-gnu_ilp32
    Target { os: "linux", families: &["unix"], arch: "aarch64", env: "musl", vendor: "unknown", abi: "", endian: "big", width: "64", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // aarch64_be-unknown-linux-musl
    Target { os: "netbsd", families: &["unix"], arch: "aarch64", env: "", vendor: "unknown", abi: "", endian: "big", width: "64", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // aarch64_be-unknown-netbsd
    Target { os: "none", families: &[], arch: "aarch64", env: "", vendor: "unknown", abi: "softfloat", endian: "big", width: "64", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // aarch64_be-unknown-none-softfloat
    Target { os: "amdhsa", families: &[], arch: "amdgpu", env: "", vendor: "amd", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // amdgcn-amd-amdhsa
    Target { os: "android", families: &["unix"], arch: "arm", env: "", vendor: "unknown", abi: "eabi", endian: "little", width: "32", atomics: &["8", "16", "32", "ptr"] }, // arm-linux-androideabi
    Target { os: "linux", families: &["unix"], arch: "arm", env: "gnu", vendor: "unknown", abi: "eabi", endian: "little", width: "32", atomics: &["8", "16", "32", "64", "ptr"] }, // arm-unknown-linux-gnueabi
    Target { os: "linux", families: &["unix"], arch: "arm", env: "gnu", vendor: "unknown", abi: "eabihf", endian: "little", width: "32", atomics: &["8", "16", "32", "64", "ptr"] }, // arm-unknown-linux-gnueabihf
    Target { os: "linux", families: &["unix"], arch: "arm", env: "musl", vendor: "unknown", abi: "eabi", endian: "little", width: "32", atomics: &["8", "16", "32", "64", "ptr"] }, // arm-unknown-linux-musleabi
    Target { os: "linux", families: &["unix"], arch: "arm", env: "musl", vendor: "unknown", abi: "eabihf", endian: "little", width: "32", atomics: &["8", "16", "32", "64", "ptr"] }, // arm-unknown-linux-musleabihf
    Target { os: "watchos", families: &["unix"], arch: "aarch64", env: "", vendor: "apple", abi: "", endian: "little", width: "32", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // arm64_32-apple-watchos
    Target { os: "windows", families: &["windows"], arch: "arm64ec", env: "msvc", vendor: "pc", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // arm64ec-pc-windows-msvc
    Target { os: "linux", families: &["unix"], arch: "arm", env: "gnu", vendor: "unknown", abi: "eabi", endian: "big", width: "32", atomics: &["8", "16", "32", "64", "ptr"] }, // armeb-unknown-linux-gnueabi
    Target { os: "none", families: &[], arch: "arm", env: "", vendor: "unknown", abi: "eabi", endian: "big", width: "32", atomics: &["8", "16", "32", "64", "ptr"] }, // armebv7r-none-eabi
    Target { os: "none", families: &[], arch: "arm", env: "", vendor: "unknown", abi: "eabihf", endian: "big", width: "32", atomics: &["8", "16", "32", "64", "ptr"] }, // armebv7r-none-eabihf
    Target { os: "none", families: &[], arch: "arm", env: "", vendor: "unknown", abi: "eabi", endian: "little", width: "32", atomics: &[] }, // armv4t-none-eabi
    Target { os: "linux", families: &["unix"], arch: "arm", env: "gnu", vendor: "unknown", abi: "eabi", endian: "little", width: "32", atomics: &["8", "16", "32", "ptr"] }, // armv4t-unknown-linux-gnueabi
    Target { os: "linux", families: &["unix"], arch: "arm", env: "musl", vendor: "unknown", abi: "eabi", endian: "little", width: "32", atomics: &["8", "16", "32", "ptr"] }, // armv5te-unknown-linux-musleabi
    Target { os: "linux", families: &["unix"], arch: "arm", env: "uclibc", vendor: "unknown", abi: "eabi", endian: "little", width: "32", atomics: &["8", "16", "32", "ptr"] }, // armv5te-unknown-linux-uclibceabi
    Target { os: "none", families: &[], arch: "arm", env: "", vendor: "unknown", abi: "eabi", endian: "little", width: "32", atomics: &["8", "16", "32", "64", "ptr"] }, // armv6-none-eabi
    Target { os: "none", families: &[], arch: "arm", env: "", vendor: "unknown", abi: "eabihf", endian: "little", width: "32", atomics: &["8", "16", "32", "64", "ptr"] }, // armv6-none-eabihf
    Target { os: "freebsd", families: &["unix"], arch: "arm", env: "", vendor: "unknown", abi: "eabihf", endian: "little", width: "32", atomics: &["8", "16", "32", "64", "ptr"] }, // armv6-unknown-freebsd
    Target { os: "netbsd", families: &["unix"], arch: "arm", env: "", vendor: "unknown", abi: "eabihf", endian: "little", width: "32", atomics: &["8", "16", "32", "64", "ptr"] }, // armv6-unknown-netbsd-eabihf
    Target { os: "horizon", families: &["unix"], arch: "arm", env: "newlib", vendor: "nintendo", abi: "eabihf", endian: "little", width: "32", atomics: &["8", "16", "32", "ptr"] }, // armv6k-nintendo-3ds
    Target { os: "android", families: &["unix"], arch: "arm", env: "", vendor: "unknown", abi: "eabi", endian: "little", width: "32", atomics: &["8", "16", "32", "64", "ptr"] }, // armv7-linux-androideabi
    Target { os: "rtems", families: &["unix"], arch: "arm", env: "newlib", vendor: "unknown", abi: "eabihf", endian: "little", width: "32", atomics: &["8", "16", "32", "64", "ptr"] }, // armv7-rtems-eabihf
    Target { os: "vita", families: &["unix"], arch: "arm", env: "newlib", vendor: "sony", abi: "eabihf", endian: "little", width: "32", atomics: &["8", "16", "32", "64", "ptr"] }, // armv7-sony-vita-newlibeabihf
    Target { os: "linux", families: &["unix"], arch: "arm", env: "ohos", vendor: "unknown", abi: "eabi", endian: "little", width: "32", atomics: &["8", "16", "32", "64", "ptr"] }, // armv7-unknown-linux-ohos
    Target { os: "linux", families: &["unix"], arch: "arm", env: "uclibc", vendor: "unknown", abi: "eabi", endian: "little", width: "32", atomics: &["8", "16", "32", "64", "ptr"] }, // armv7-unknown-linux-uclibceabi
    Target { os: "linux", families: &["unix"], arch: "arm", env: "uclibc", vendor: "unknown", abi: "eabihf", endian: "little", width: "32", atomics: &["8", "16", "32", "64", "ptr"] }, // armv7-unknown-linux-uclibceabihf
    Target { os: "trusty", families: &[], arch: "arm", env: "", vendor: "unknown", abi: "eabi", endian: "little", width: "32", atomics: &["8", "16", "32", "64", "ptr"] }, // armv7-unknown-trusty
    Target { os: "vxworks", families: &["unix"], arch: "arm", env: "gnu", vendor: "wrs", abi: "eabihf", endian: "little", width: "32", atomics: &["8", "16", "32", "64", "ptr"] }, // armv7-wrs-vxworks-eabihf
    Target { os: "solid_asp3", families: &[], arch: "arm", env: "", vendor: "kmc", abi: "eabi", endian: "little", width: "32", atomics: &["8", "16", "32", "64", "ptr"] }, // armv7a-kmc-solid_asp3-eabi
    Target { os: "solid_asp3", families: &[], arch: "arm", env: "", vendor: "kmc", abi: "eabihf", endian: "little", width: "32", atomics: &["8", "16", "32", "64", "ptr"] }, // armv7a-kmc-solid_asp3-eabihf
    Target { os: "nuttx", families: &["unix"], arch: "arm", env: "", vendor: "unknown", abi: "eabi", endian: "little", width: "32", atomics: &["8", "16", "32", "64", "ptr"] }, // armv7a-nuttx-eabi
    Target { os: "nuttx", families: &["unix"], arch: "arm", env: "", vendor: "unknown", abi: "eabihf", endian: "little", width: "32", atomics: &["8", "16", "32", "64", "ptr"] }, // armv7a-nuttx-eabihf
    Target { os: "vexos", families: &[], arch: "arm", env: "v5", vendor: "vex", abi: "eabihf", endian: "little", width: "32", atomics: &["8", "16", "32", "64", "ptr"] }, // armv7a-vex-v5
    Target { os: "watchos", families: &["unix"], arch: "arm", env: "", vendor: "apple", abi: "", endian: "little", width: "32", atomics: &["8", "16", "32", "64", "ptr"] }, // armv7k-apple-watchos
    Target { os: "ios", families: &["unix"], arch: "arm", env: "", vendor: "apple", abi: "", endian: "little", width: "32", atomics: &["8", "16", "32", "64", "ptr"] }, // armv7s-apple-ios
    Target { os: "none", families: &[], arch: "avr", env: "", vendor: "unknown", abi: "", endian: "little", width: "16", atomics: &[] }, // avr-none
    Target { os: "none", families: &[], arch: "bpf", env: "", vendor: "unknown", abi: "", endian: "big", width: "64", atomics: &[] }, // bpfeb-unknown-none
    Target { os: "none", families: &[], arch: "bpf", env: "", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &[] }, // bpfel-unknown-none
    Target { os: "linux", families: &["unix"], arch: "csky", env: "gnu", vendor: "unknown", abi: "abiv2", endian: "little", width: "32", atomics: &["8", "16", "32", "ptr"] }, // csky-unknown-linux-gnuabiv2
    Target { os: "linux", families: &["unix"], arch: "csky", env: "gnu", vendor: "unknown", abi: "abiv2hf", endian: "little", width: "32", atomics: &["8", "16", "32", "ptr"] }, // csky-unknown-linux-gnuabiv2hf
    Target { os: "linux", families: &["unix"], arch: "hexagon", env: "musl", vendor: "unknown", abi: "", endian: "little", width: "32", atomics: &["8", "16", "32", "ptr"] }, // hexagon-unknown-linux-musl
    Target { os: "none", families: &[], arch: "hexagon", env: "", vendor: "unknown", abi: "", endian: "little", width: "32", atomics: &["8", "16", "32", "ptr"] }, // hexagon-unknown-none-elf
    Target { os: "qurt", families: &["unix"], arch: "hexagon", env: "", vendor: "unknown", abi: "", endian: "little", width: "32", atomics: &["8", "16", "32", "ptr"] }, // hexagon-unknown-qurt
    Target { os: "ios", families: &["unix"], arch: "x86", env: "sim", vendor: "apple", abi: "sim", endian: "little", width: "32", atomics: &["8", "16", "32", "64", "ptr"] }, // i386-apple-ios
    Target { os: "linux", families: &["unix"], arch: "x86", env: "gnu", vendor: "unknown", abi: "", endian: "little", width: "32", atomics: &["8", "16", "32", "64", "ptr"] }, // i586-unknown-linux-gnu
    Target { os: "linux", families: &["unix"], arch: "x86", env: "musl", vendor: "unknown", abi: "", endian: "little", width: "32", atomics: &["8", "16", "32", "64", "ptr"] }, // i586-unknown-linux-musl
    Target { os: "netbsd", families: &["unix"], arch: "x86", env: "", vendor: "unknown", abi: "", endian: "little", width: "32", atomics: &["8", "16", "32", "64", "ptr"] }, // i586-unknown-netbsd
    Target { os: "redox", families: &["unix"], arch: "x86", env: "relibc", vendor: "unknown", abi: "", endian: "little", width: "32", atomics: &["8", "16", "32", "64", "ptr"] }, // i586-unknown-redox
    Target { os: "macos", families: &["unix"], arch: "x86", env: "", vendor: "apple", abi: "", endian: "little", width: "32", atomics: &["8", "16", "32", "64", "ptr"] }, // i686-apple-darwin
    Target { os: "android", families: &["unix"], arch: "x86", env: "", vendor: "unknown", abi: "", endian: "little", width: "32", atomics: &["8", "16", "32", "64", "ptr"] }, // i686-linux-android
    Target { os: "nto", families: &["unix"], arch: "x86", env: "nto70", vendor: "pc", abi: "", endian: "little", width: "32", atomics: &["8", "16", "32", "64", "ptr"] }, // i686-pc-nto-qnx700
    Target { os: "windows", families: &["windows"], arch: "x86", env: "gnu", vendor: "pc", abi: "", endian: "little", width: "32", atomics: &["8", "16", "32", "64", "ptr"] }, // i686-pc-windows-gnu
    Target { os: "windows", families: &["windows"], arch: "x86", env: "gnu", vendor: "pc", abi: "llvm", endian: "little", width: "32", atomics: &["8", "16", "32", "64", "ptr"] }, // i686-pc-windows-gnullvm
    Target { os: "windows", families: &["windows"], arch: "x86", env: "msvc", vendor: "pc", abi: "", endian: "little", width: "32", atomics: &["8", "16", "32", "64", "ptr"] }, // i686-pc-windows-msvc
    Target { os: "freebsd", families: &["unix"], arch: "x86", env: "", vendor: "unknown", abi: "", endian: "little", width: "32", atomics: &["8", "16", "32", "64", "ptr"] }, // i686-unknown-freebsd
    Target { os: "haiku", families: &["unix"], arch: "x86", env: "", vendor: "unknown", abi: "", endian: "little", width: "32", atomics: &["8", "16", "32", "64", "ptr"] }, // i686-unknown-haiku
    Target { os: "helenos", families: &[], arch: "x86", env: "", vendor: "unknown", abi: "", endian: "little", width: "32", atomics: &["8", "16", "32", "64", "ptr"] }, // i686-unknown-helenos
    Target { os: "hurd", families: &["unix"], arch: "x86", env: "gnu", vendor: "unknown", abi: "", endian: "little", width: "32", atomics: &["8", "16", "32", "64", "ptr"] }, // i686-unknown-hurd-gnu
    Target { os: "openbsd", families: &["unix"], arch: "x86", env: "", vendor: "unknown", abi: "", endian: "little", width: "32", atomics: &["8", "16", "32", "64", "ptr"] }, // i686-unknown-openbsd
    Target { os: "uefi", families: &[], arch: "x86", env: "", vendor: "unknown", abi: "", endian: "little", width: "32", atomics: &["8", "16", "32", "64", "ptr"] }, // i686-unknown-uefi
    Target { os: "windows", families: &["windows"], arch: "x86", env: "gnu", vendor: "uwp", abi: "uwp", endian: "little", width: "32", atomics: &["8", "16", "32", "64", "ptr"] }, // i686-uwp-windows-gnu
    Target { os: "windows", families: &["windows"], arch: "x86", env: "msvc", vendor: "uwp", abi: "uwp", endian: "little", width: "32", atomics: &["8", "16", "32", "64", "ptr"] }, // i686-uwp-windows-msvc
    Target { os: "windows", families: &["windows"], arch: "x86", env: "gnu", vendor: "win7", abi: "", endian: "little", width: "32", atomics: &["8", "16", "32", "64", "ptr"] }, // i686-win7-windows-gnu
    Target { os: "windows", families: &["windows"], arch: "x86", env: "msvc", vendor: "win7", abi: "", endian: "little", width: "32", atomics: &["8", "16", "32", "64", "ptr"] }, // i686-win7-windows-msvc
    Target { os: "vxworks", families: &["unix"], arch: "x86", env: "gnu", vendor: "wrs", abi: "", endian: "little", width: "32", atomics: &["8", "16", "32", "64", "ptr"] }, // i686-wrs-vxworks
    Target { os: "none", families: &[], arch: "loongarch32", env: "", vendor: "unknown", abi: "", endian: "little", width: "32", atomics: &["8", "16", "32", "ptr"] }, // loongarch32-unknown-none
    Target { os: "none", families: &[], arch: "loongarch32", env: "", vendor: "unknown", abi: "softfloat", endian: "little", width: "32", atomics: &["8", "16", "32", "ptr"] }, // loongarch32-unknown-none-softfloat
    Target { os: "linux", families: &["unix"], arch: "loongarch64", env: "gnu", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // loongarch64-unknown-linux-gnu
    Target { os: "linux", families: &["unix"], arch: "loongarch64", env: "musl", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // loongarch64-unknown-linux-musl
    Target { os: "linux", families: &["unix"], arch: "loongarch64", env: "ohos", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // loongarch64-unknown-linux-ohos
    Target { os: "none", families: &[], arch: "loongarch64", env: "", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // loongarch64-unknown-none
    Target { os: "none", families: &[], arch: "loongarch64", env: "", vendor: "unknown", abi: "softfloat", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // loongarch64-unknown-none-softfloat
    Target { os: "linux", families: &["unix"], arch: "m68k", env: "gnu", vendor: "unknown", abi: "", endian: "big", width: "32", atomics: &["8", "16", "32", "ptr"] }, // m68k-unknown-linux-gnu
    Target { os: "none", families: &[], arch: "m68k", env: "", vendor: "unknown", abi: "", endian: "big", width: "32", atomics: &["8", "16", "32", "ptr"] }, // m68k-unknown-none-elf
    Target { os: "none", families: &[], arch: "mips", env: "", vendor: "mti", abi: "", endian: "big", width: "32", atomics: &["8", "16", "32", "ptr"] }, // mips-mti-none-elf
    Target { os: "linux", families: &["unix"], arch: "mips", env: "gnu", vendor: "unknown", abi: "", endian: "big", width: "32", atomics: &["8", "16", "32", "ptr"] }, // mips-unknown-linux-gnu
    Target { os: "linux", families: &["unix"], arch: "mips", env: "musl", vendor: "unknown", abi: "", endian: "big", width: "32", atomics: &["8", "16", "32", "ptr"] }, // mips-unknown-linux-musl
    Target { os: "linux", families: &["unix"], arch: "mips", env: "uclibc", vendor: "unknown", abi: "", endian: "big", width: "32", atomics: &["8", "16", "32", "ptr"] }, // mips-unknown-linux-uclibc
    Target { os: "linux", families: &["unix"], arch: "mips64", env: "musl", vendor: "openwrt", abi: "abi64", endian: "big", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // mips64-openwrt-linux-musl
    Target { os: "linux", families: &["unix"], arch: "mips64", env: "gnu", vendor: "unknown", abi: "abi64", endian: "big", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // mips64-unknown-linux-gnuabi64
    Target { os: "linux", families: &["unix"], arch: "mips64", env: "musl", vendor: "unknown", abi: "abi64", endian: "big", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // mips64-unknown-linux-muslabi64
    Target { os: "linux", families: &["unix"], arch: "mips64", env: "gnu", vendor: "unknown", abi: "abi64", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // mips64el-unknown-linux-gnuabi64
    Target { os: "linux", families: &["unix"], arch: "mips64", env: "musl", vendor: "unknown", abi: "abi64", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // mips64el-unknown-linux-muslabi64
    Target { os: "none", families: &[], arch: "mips", env: "", vendor: "mti", abi: "", endian: "little", width: "32", atomics: &["8", "16", "32", "ptr"] }, // mipsel-mti-none-elf
    Target { os: "psp", families: &[], arch: "mips", env: "", vendor: "sony", abi: "", endian: "little", width: "32", atomics: &["8", "16", "32", "ptr"] }, // mipsel-sony-psp
    Target { os: "psx", families: &[], arch: "mips", env: "", vendor: "sony", abi: "", endian: "little", width: "32", atomics: &[] }, // mipsel-sony-psx
    Target { os: "linux", families: &["unix"], arch: "mips", env: "gnu", vendor: "unknown", abi: "", endian: "little", width: "32", atomics: &["8", "16", "32", "ptr"] }, // mipsel-unknown-linux-gnu
    Target { os: "linux", families: &["unix"], arch: "mips", env: "musl", vendor: "unknown", abi: "", endian: "little", width: "32", atomics: &["8", "16", "32", "ptr"] }, // mipsel-unknown-linux-musl
    Target { os: "linux", families: &["unix"], arch: "mips", env: "uclibc", vendor: "unknown", abi: "", endian: "little", width: "32", atomics: &["8", "16", "32", "ptr"] }, // mipsel-unknown-linux-uclibc
    Target { os: "netbsd", families: &["unix"], arch: "mips", env: "", vendor: "unknown", abi: "", endian: "little", width: "32", atomics: &["8", "16", "32", "ptr"] }, // mipsel-unknown-netbsd
    Target { os: "none", families: &[], arch: "mips", env: "", vendor: "unknown", abi: "", endian: "little", width: "32", atomics: &["8", "16", "32", "ptr"] }, // mipsel-unknown-none
    Target { os: "linux", families: &["unix"], arch: "mips32r6", env: "gnu", vendor: "unknown", abi: "", endian: "big", width: "32", atomics: &["8", "16", "32", "ptr"] }, // mipsisa32r6-unknown-linux-gnu
    Target { os: "linux", families: &["unix"], arch: "mips32r6", env: "gnu", vendor: "unknown", abi: "", endian: "little", width: "32", atomics: &["8", "16", "32", "ptr"] }, // mipsisa32r6el-unknown-linux-gnu
    Target { os: "linux", families: &["unix"], arch: "mips64r6", env: "gnu", vendor: "unknown", abi: "abi64", endian: "big", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // mipsisa64r6-unknown-linux-gnuabi64
    Target { os: "linux", families: &["unix"], arch: "mips64r6", env: "gnu", vendor: "unknown", abi: "abi64", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // mipsisa64r6el-unknown-linux-gnuabi64
    Target { os: "none", families: &[], arch: "msp430", env: "", vendor: "unknown", abi: "", endian: "little", width: "16", atomics: &[] }, // msp430-none-elf
    Target { os: "cuda", families: &[], arch: "nvptx64", env: "", vendor: "nvidia", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // nvptx64-nvidia-cuda
    Target { os: "freebsd", families: &["unix"], arch: "powerpc", env: "", vendor: "unknown", abi: "", endian: "big", width: "32", atomics: &["8", "16", "32", "ptr"] }, // powerpc-unknown-freebsd
    Target { os: "helenos", families: &[], arch: "powerpc", env: "", vendor: "unknown", abi: "", endian: "big", width: "32", atomics: &["8", "16", "32", "ptr"] }, // powerpc-unknown-helenos
    Target { os: "linux", families: &["unix"], arch: "powerpc", env: "gnu", vendor: "unknown", abi: "", endian: "big", width: "32", atomics: &["8", "16", "32", "ptr"] }, // powerpc-unknown-linux-gnu
    Target { os: "linux", families: &["unix"], arch: "powerpc", env: "gnu", vendor: "unknown", abi: "spe", endian: "big", width: "32", atomics: &["8", "16", "32", "ptr"] }, // powerpc-unknown-linux-gnuspe
    Target { os: "linux", families: &["unix"], arch: "powerpc", env: "musl", vendor: "unknown", abi: "", endian: "big", width: "32", atomics: &["8", "16", "32", "ptr"] }, // powerpc-unknown-linux-musl
    Target { os: "linux", families: &["unix"], arch: "powerpc", env: "musl", vendor: "unknown", abi: "spe", endian: "big", width: "32", atomics: &["8", "16", "32", "ptr"] }, // powerpc-unknown-linux-muslspe
    Target { os: "netbsd", families: &["unix"], arch: "powerpc", env: "", vendor: "unknown", abi: "", endian: "big", width: "32", atomics: &["8", "16", "32", "ptr"] }, // powerpc-unknown-netbsd
    Target { os: "openbsd", families: &["unix"], arch: "powerpc", env: "", vendor: "unknown", abi: "", endian: "big", width: "32", atomics: &["8", "16", "32", "ptr"] }, // powerpc-unknown-openbsd
    Target { os: "vxworks", families: &["unix"], arch: "powerpc", env: "gnu", vendor: "wrs", abi: "", endian: "big", width: "32", atomics: &["8", "16", "32", "ptr"] }, // powerpc-wrs-vxworks
    Target { os: "vxworks", families: &["unix"], arch: "powerpc", env: "gnu", vendor: "wrs", abi: "spe", endian: "big", width: "32", atomics: &["8", "16", "32", "ptr"] }, // powerpc-wrs-vxworks-spe
    Target { os: "aix", families: &["unix"], arch: "powerpc64", env: "", vendor: "ibm", abi: "vec-extabi", endian: "big", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // powerpc64-ibm-aix
    Target { os: "freebsd", families: &["unix"], arch: "powerpc64", env: "", vendor: "unknown", abi: "elfv2", endian: "big", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // powerpc64-unknown-freebsd
    Target { os: "linux", families: &["unix"], arch: "powerpc64", env: "gnu", vendor: "unknown", abi: "elfv1", endian: "big", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // powerpc64-unknown-linux-gnu
    Target { os: "linux", families: &["unix"], arch: "powerpc64", env: "musl", vendor: "unknown", abi: "elfv2", endian: "big", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // powerpc64-unknown-linux-musl
    Target { os: "openbsd", families: &["unix"], arch: "powerpc64", env: "", vendor: "unknown", abi: "elfv2", endian: "big", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // powerpc64-unknown-openbsd
    Target { os: "vxworks", families: &["unix"], arch: "powerpc64", env: "gnu", vendor: "wrs", abi: "elfv1", endian: "big", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // powerpc64-wrs-vxworks
    Target { os: "freebsd", families: &["unix"], arch: "powerpc64", env: "", vendor: "unknown", abi: "elfv2", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // powerpc64le-unknown-freebsd
    Target { os: "linux", families: &["unix"], arch: "powerpc64", env: "gnu", vendor: "unknown", abi: "elfv2", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // powerpc64le-unknown-linux-gnu
    Target { os: "linux", families: &["unix"], arch: "powerpc64", env: "musl", vendor: "unknown", abi: "elfv2", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // powerpc64le-unknown-linux-musl
    Target { os: "vxworks", families: &["unix"], arch: "riscv32", env: "gnu", vendor: "wrs", abi: "", endian: "little", width: "32", atomics: &["8", "16", "32", "ptr"] }, // riscv32-wrs-vxworks
    Target { os: "none", families: &[], arch: "riscv32", env: "", vendor: "unknown", abi: "ilp32e", endian: "little", width: "32", atomics: &[] }, // riscv32e-unknown-none-elf
    Target { os: "linux", families: &["unix"], arch: "riscv32", env: "gnu", vendor: "unknown", abi: "", endian: "little", width: "32", atomics: &["8", "16", "32", "ptr"] }, // riscv32gc-unknown-linux-gnu
    Target { os: "linux", families: &["unix"], arch: "riscv32", env: "musl", vendor: "unknown", abi: "", endian: "little", width: "32", atomics: &["8", "16", "32", "ptr"] }, // riscv32gc-unknown-linux-musl
    Target { os: "none", families: &[], arch: "riscv32", env: "", vendor: "unknown", abi: "", endian: "little", width: "32", atomics: &[] }, // riscv32i-unknown-none-elf
    Target { os: "zkvm", families: &[], arch: "riscv32", env: "", vendor: "risc0", abi: "", endian: "little", width: "32", atomics: &["8", "16", "32", "64", "ptr"] }, // riscv32im-risc0-zkvm-elf
    Target { os: "none", families: &[], arch: "riscv32", env: "", vendor: "unknown", abi: "", endian: "little", width: "32", atomics: &["8", "16", "32", "ptr"] }, // riscv32ima-unknown-none-elf
    Target { os: "espidf", families: &["unix"], arch: "riscv32", env: "newlib", vendor: "espressif", abi: "", endian: "little", width: "32", atomics: &["8", "16", "32", "ptr"] }, // riscv32imac-esp-espidf
    Target { os: "nuttx", families: &["unix"], arch: "riscv32", env: "", vendor: "unknown", abi: "", endian: "little", width: "32", atomics: &["8", "16", "32", "ptr"] }, // riscv32imac-unknown-nuttx-elf
    Target { os: "xous", families: &[], arch: "riscv32", env: "", vendor: "unknown", abi: "", endian: "little", width: "32", atomics: &["8", "16", "32", "ptr"] }, // riscv32imac-unknown-xous-elf
    Target { os: "android", families: &["unix"], arch: "riscv64", env: "", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // riscv64-linux-android
    Target { os: "vxworks", families: &["unix"], arch: "riscv64", env: "gnu", vendor: "wrs", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // riscv64-wrs-vxworks
    Target { os: "linux", families: &["unix"], arch: "riscv64", env: "gnu", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // riscv64a23-unknown-linux-gnu
    Target { os: "freebsd", families: &["unix"], arch: "riscv64", env: "", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // riscv64gc-unknown-freebsd
    Target { os: "fuchsia", families: &["unix"], arch: "riscv64", env: "", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // riscv64gc-unknown-fuchsia
    Target { os: "hermit", families: &[], arch: "riscv64", env: "", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // riscv64gc-unknown-hermit
    Target { os: "linux", families: &["unix"], arch: "riscv64", env: "musl", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // riscv64gc-unknown-linux-musl
    Target { os: "managarm", families: &["unix"], arch: "riscv64", env: "mlibc", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // riscv64gc-unknown-managarm-mlibc
    Target { os: "netbsd", families: &["unix"], arch: "riscv64", env: "", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // riscv64gc-unknown-netbsd
    Target { os: "none", families: &[], arch: "riscv64", env: "", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // riscv64gc-unknown-none-elf
    Target { os: "nuttx", families: &["unix"], arch: "riscv64", env: "", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // riscv64gc-unknown-nuttx-elf
    Target { os: "openbsd", families: &["unix"], arch: "riscv64", env: "", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // riscv64gc-unknown-openbsd
    Target { os: "redox", families: &["unix"], arch: "riscv64", env: "relibc", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // riscv64gc-unknown-redox
    Target { os: "none", families: &[], arch: "riscv64", env: "", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &[] }, // riscv64im-unknown-none-elf
    Target { os: "linux", families: &["unix"], arch: "s390x", env: "gnu", vendor: "unknown", abi: "", endian: "big", width: "64", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // s390x-unknown-linux-gnu
    Target { os: "linux", families: &["unix"], arch: "s390x", env: "musl", vendor: "unknown", abi: "", endian: "big", width: "64", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // s390x-unknown-linux-musl
    Target { os: "none", families: &[], arch: "s390x", env: "", vendor: "unknown", abi: "softfloat", endian: "big", width: "64", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // s390x-unknown-none-softfloat
    Target { os: "linux", families: &["unix"], arch: "sparc", env: "gnu", vendor: "unknown", abi: "", endian: "big", width: "32", atomics: &["8", "16", "32", "ptr"] }, // sparc-unknown-linux-gnu
    Target { os: "none", families: &[], arch: "sparc", env: "", vendor: "unknown", abi: "", endian: "big", width: "32", atomics: &["8", "16", "32", "ptr"] }, // sparc-unknown-none-elf
    Target { os: "helenos", families: &[], arch: "sparc64", env: "", vendor: "unknown", abi: "", endian: "big", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // sparc64-unknown-helenos
    Target { os: "linux", families: &["unix"], arch: "sparc64", env: "gnu", vendor: "unknown", abi: "", endian: "big", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // sparc64-unknown-linux-gnu
    Target { os: "netbsd", families: &["unix"], arch: "sparc64", env: "", vendor: "unknown", abi: "", endian: "big", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // sparc64-unknown-netbsd
    Target { os: "openbsd", families: &["unix"], arch: "sparc64", env: "", vendor: "unknown", abi: "", endian: "big", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // sparc64-unknown-openbsd
    Target { os: "solaris", families: &["unix"], arch: "sparc64", env: "", vendor: "sun", abi: "", endian: "big", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // sparcv9-sun-solaris
    Target { os: "none", families: &[], arch: "arm", env: "", vendor: "unknown", abi: "eabi", endian: "little", width: "32", atomics: &["8", "16", "32", "ptr"] }, // thumbv6-none-eabi
    Target { os: "nuttx", families: &["unix"], arch: "arm", env: "", vendor: "unknown", abi: "eabi", endian: "little", width: "32", atomics: &["8", "16", "32", "ptr"] }, // thumbv6m-nuttx-eabi
    Target { os: "windows", families: &["windows"], arch: "arm", env: "msvc", vendor: "pc", abi: "", endian: "little", width: "32", atomics: &["8", "16", "32", "64", "ptr"] }, // thumbv7a-pc-windows-msvc
    Target { os: "windows", families: &["windows"], arch: "arm", env: "msvc", vendor: "uwp", abi: "uwp", endian: "little", width: "32", atomics: &["8", "16", "32", "64", "ptr"] }, // thumbv7a-uwp-windows-msvc
    Target { os: "none", families: &[], arch: "arm", env: "", vendor: "unknown", abi: "eabihf", endian: "little", width: "32", atomics: &["8", "16", "32", "ptr"] }, // thumbv7em-none-eabihf
    Target { os: "nuttx", families: &["unix"], arch: "arm", env: "", vendor: "unknown", abi: "eabihf", endian: "little", width: "32", atomics: &["8", "16", "32", "ptr"] }, // thumbv7em-nuttx-eabihf
    Target { os: "emscripten", families: &["unix", "wasm"], arch: "wasm32", env: "", vendor: "unknown", abi: "", endian: "little", width: "32", atomics: &["8", "16", "32", "64", "ptr"] }, // wasm32-unknown-emscripten
    Target { os: "linux", families: &["unix", "wasm"], arch: "wasm32", env: "musl", vendor: "unknown", abi: "", endian: "little", width: "32", atomics: &["8", "16", "32", "64", "ptr"] }, // wasm32-wali-linux-musl
    Target { os: "wasi", families: &["wasm"], arch: "wasm32", env: "p1", vendor: "unknown", abi: "", endian: "little", width: "32", atomics: &["8", "16", "32", "64", "ptr"] }, // wasm32-wasip1
    Target { os: "wasi", families: &["wasm"], arch: "wasm32", env: "p2", vendor: "unknown", abi: "", endian: "little", width: "32", atomics: &["8", "16", "32", "64", "ptr"] }, // wasm32-wasip2
    Target { os: "wasi", families: &["wasm"], arch: "wasm32", env: "p3", vendor: "unknown", abi: "", endian: "little", width: "32", atomics: &["8", "16", "32", "64", "ptr"] }, // wasm32-wasip3
    Target { os: "none", families: &["wasm"], arch: "wasm32", env: "", vendor: "unknown", abi: "", endian: "little", width: "32", atomics: &["8", "16", "32", "64", "ptr"] }, // wasm32v1-none
    Target { os: "unknown", families: &["wasm"], arch: "wasm64", env: "", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // wasm64-unknown-unknown
    Target { os: "macos", families: &["unix"], arch: "x86_64", env: "", vendor: "apple", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // x86_64-apple-darwin
    Target { os: "ios", families: &["unix"], arch: "x86_64", env: "sim", vendor: "apple", abi: "sim", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // x86_64-apple-ios
    Target { os: "ios", families: &["unix"], arch: "x86_64", env: "macabi", vendor: "apple", abi: "macabi", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // x86_64-apple-ios-macabi
    Target { os: "tvos", families: &["unix"], arch: "x86_64", env: "sim", vendor: "apple", abi: "sim", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // x86_64-apple-tvos
    Target { os: "watchos", families: &["unix"], arch: "x86_64", env: "sim", vendor: "apple", abi: "sim", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // x86_64-apple-watchos-sim
    Target { os: "unknown", families: &[], arch: "x86_64", env: "sgx", vendor: "fortanix", abi: "fortanix", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // x86_64-fortanix-unknown-sgx
    Target { os: "android", families: &["unix"], arch: "x86_64", env: "", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // x86_64-linux-android
    Target { os: "lynxos178", families: &["unix"], arch: "x86_64", env: "", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // x86_64-lynx-lynxos178
    Target { os: "cygwin", families: &["unix"], arch: "x86_64", env: "", vendor: "pc", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // x86_64-pc-cygwin
    Target { os: "nto", families: &["unix"], arch: "x86_64", env: "nto71", vendor: "pc", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // x86_64-pc-nto-qnx710
    Target { os: "nto", families: &["unix"], arch: "x86_64", env: "nto71_iosock", vendor: "pc", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // x86_64-pc-nto-qnx710_iosock
    Target { os: "nto", families: &["unix"], arch: "x86_64", env: "nto80", vendor: "pc", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // x86_64-pc-nto-qnx800
    Target { os: "solaris", families: &["unix"], arch: "x86_64", env: "", vendor: "pc", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // x86_64-pc-solaris
    Target { os: "windows", families: &["windows"], arch: "x86_64", env: "gnu", vendor: "pc", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // x86_64-pc-windows-gnu
    Target { os: "windows", families: &["windows"], arch: "x86_64", env: "gnu", vendor: "pc", abi: "llvm", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // x86_64-pc-windows-gnullvm
    Target { os: "linux", families: &["unix"], arch: "x86_64", env: "musl", vendor: "unikraft", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // x86_64-unikraft-linux-musl
    Target { os: "dragonfly", families: &["unix"], arch: "x86_64", env: "", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // x86_64-unknown-dragonfly
    Target { os: "freebsd", families: &["unix"], arch: "x86_64", env: "", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // x86_64-unknown-freebsd
    Target { os: "fuchsia", families: &["unix"], arch: "x86_64", env: "", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // x86_64-unknown-fuchsia
    Target { os: "haiku", families: &["unix"], arch: "x86_64", env: "", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // x86_64-unknown-haiku
    Target { os: "helenos", families: &[], arch: "x86_64", env: "", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // x86_64-unknown-helenos
    Target { os: "hermit", families: &[], arch: "x86_64", env: "", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // x86_64-unknown-hermit
    Target { os: "hurd", families: &["unix"], arch: "x86_64", env: "gnu", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // x86_64-unknown-hurd-gnu
    Target { os: "illumos", families: &["unix"], arch: "x86_64", env: "", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // x86_64-unknown-illumos
    Target { os: "l4re", families: &["unix"], arch: "x86_64", env: "uclibc", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // x86_64-unknown-l4re-uclibc
    Target { os: "linux", families: &["unix"], arch: "x86_64", env: "gnu", vendor: "unknown", abi: "x32", endian: "little", width: "32", atomics: &["8", "16", "32", "64", "ptr"] }, // x86_64-unknown-linux-gnux32
    Target { os: "linux", families: &["unix"], arch: "x86_64", env: "musl", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // x86_64-unknown-linux-musl
    Target { os: "linux", families: &["unix"], arch: "x86_64", env: "", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // x86_64-unknown-linux-none
    Target { os: "linux", families: &["unix"], arch: "x86_64", env: "ohos", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // x86_64-unknown-linux-ohos
    Target { os: "managarm", families: &["unix"], arch: "x86_64", env: "mlibc", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // x86_64-unknown-managarm-mlibc
    Target { os: "motor", families: &[], arch: "x86_64", env: "", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // x86_64-unknown-motor
    Target { os: "netbsd", families: &["unix"], arch: "x86_64", env: "", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // x86_64-unknown-netbsd
    Target { os: "none", families: &[], arch: "x86_64", env: "", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // x86_64-unknown-none
    Target { os: "openbsd", families: &["unix"], arch: "x86_64", env: "", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // x86_64-unknown-openbsd
    Target { os: "redox", families: &["unix"], arch: "x86_64", env: "relibc", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // x86_64-unknown-redox
    Target { os: "trusty", families: &[], arch: "x86_64", env: "", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // x86_64-unknown-trusty
    Target { os: "uefi", families: &[], arch: "x86_64", env: "", vendor: "unknown", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // x86_64-unknown-uefi
    Target { os: "windows", families: &["windows"], arch: "x86_64", env: "gnu", vendor: "uwp", abi: "uwp", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // x86_64-uwp-windows-gnu
    Target { os: "windows", families: &["windows"], arch: "x86_64", env: "msvc", vendor: "uwp", abi: "uwp", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "128", "ptr"] }, // x86_64-uwp-windows-msvc
    Target { os: "windows", families: &["windows"], arch: "x86_64", env: "gnu", vendor: "win7", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // x86_64-win7-windows-gnu
    Target { os: "windows", families: &["windows"], arch: "x86_64", env: "msvc", vendor: "win7", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // x86_64-win7-windows-msvc
    Target { os: "vxworks", families: &["unix"], arch: "x86_64", env: "gnu", vendor: "wrs", abi: "", endian: "little", width: "64", atomics: &["8", "16", "32", "64", "ptr"] }, // x86_64-wrs-vxworks
    Target { os: "espidf", families: &["unix"], arch: "xtensa", env: "newlib", vendor: "espressif", abi: "", endian: "little", width: "32", atomics: &["8", "16", "32", "ptr"] }, // xtensa-esp32-espidf
    Target { os: "none", families: &[], arch: "xtensa", env: "", vendor: "espressif", abi: "", endian: "little", width: "32", atomics: &["8", "16", "32", "ptr"] }, // xtensa-esp32-none-elf
    Target { os: "none", families: &[], arch: "xtensa", env: "", vendor: "espressif", abi: "", endian: "little", width: "32", atomics: &[] }, // xtensa-esp32s2-none-elf
];
