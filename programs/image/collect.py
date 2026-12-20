"""Compile untouched frozen sketches to relocatable RV32IM code. No SDK linking."""

from pathlib import Path
import json, hashlib, os, subprocess, sys, concurrent.futures as cf

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
OUT = ROOT / "build/images"
SDK = Path(os.environ.get("ARDUINO_CORE", ROOT.parent / "sdk")).resolve()
LIBS = Path(
    os.environ.get("IDF_LIBS", ROOT.parent / "libs/esp32-arduino-libs")
).resolve()
ROWS = json.loads((HERE.parent / "frozen.json").read_text())["programs"]
P = "riscv32-esp-elf-"


def compile_input(i, out=OUT):
    r = ROWS[i - 1]
    d = out / f"{i:03}"
    d.mkdir(parents=True, exist_ok=True)
    (d / "sketch.o").unlink(missing_ok=True)
    f = SDK / r["path"]
    b = f.read_bytes()
    if hashlib.sha1(f"blob {len(b)}\0".encode() + b).hexdigest() != r["blob"]:
        raise ValueError(f)
    chip = "esp32c3"
    if r["family"] in ("Zigbee", "OpenThread") or f.stem == "LEDCGammaFade":
        chip = "esp32c6"
    if r["family"] in ("SD_MMC", "USB") and f.stem != "HWCDC_Events":
        chip = "esp32p4"
    lib = LIBS / chip
    flags = [
        "-DARDUINO_USB_MODE=" + str(int(chip != "esp32p4")),
        "-DARDUINO_USB_CDC_ON_BOOT=0",
        "-DARDUINO_USB_MSC_ON_BOOT=0",
        "-DARDUINO_USB_DFU_ON_BOOT=0",
    ]
    if r["family"] == "Zigbee":
        flags += [
            "-DZIGBEE_MODE_" + ("ZCZR" if b"ifndef ZIGBEE_MODE_ZCZR" in b else "ED")
        ]
    # Equivalent to the missing Arduino auto-prototypes; no definitions here.
    extra = []
    for proto in [
        "void onEvent(arduino_event_id_t event, arduino_event_info_t info)",
        "void rebootEspWithReason(String reason)",
        "void drawGraph()",
    ]:
        if proto + " {" in b.decode():
            extra.append(proto + ";")
    if b"void onEvent(arduino_event_id_t event," in b:
        extra.insert(0, "#include <Network.h>")
    if b"void testAndReport(uint8_t" in b:
        extra.append("void testAndReport(uint8_t,bool);")
    if b"touchRead(" in b or b"touchAttachInterrupt(" in b:
        extra += [
            "constexpr int T1=1,T2=2,T3=3;",
            'extern "C" {void touchAttachInterrupt(uint8_t,void(*)(),uint32_t); bool touchInterruptGetLastStatus(uint8_t); void touchInterruptSetThresholdDirection(bool); uint32_t touchRead(uint8_t);}',
        ]
    # Added after the first evaluation. These names describe a virtual RTC bank.
    if b"esp_sleep_enable_ext0_wakeup(" in b:
        extra += [
            "constexpr gpio_num_t GPIO_NUM_33 = (gpio_num_t)33;",
            'extern "C" {esp_err_t esp_sleep_enable_ext0_wakeup(gpio_num_t,int); esp_err_t rtc_gpio_pullup_dis(gpio_num_t); esp_err_t rtc_gpio_pulldown_en(gpio_num_t);}',
        ]
    if b"touchSleepWakeUpEnable(" in b:
        extra += [
            "constexpr int T3=3,T7=7;",
            'extern "C" {touch_pad_t esp_sleep_get_touchpad_wakeup_status(); void touchSleepWakeUpEnable(uint8_t,uint32_t);}',
        ]
    if b"esp32/ulp.h" in b:
        root = LIBS / "esp32/include"
        flags += [
            "-I" + str(root / k)
            for k in ("ulp/ulp_common/include", "ulp/ulp_fsm/include")
        ] + ["-idirafter", str(root / "soc/esp32/register")]
        extra += [
            "#define DR_REG_RTCIO_BASE 0x60008400",
            "#define DR_REG_SENS_BASE 0x60008800",
            '#include "esp32/ulp.h"',
            "#undef RTC_SLOW_MEM",
            "extern uint32_t virtual_rtc[256];",
            "#define RTC_SLOW_MEM virtual_rtc",
            'extern "C" {esp_err_t rtc_gpio_init(gpio_num_t); esp_err_t rtc_gpio_set_direction(gpio_num_t,int); esp_err_t rtc_gpio_set_level(gpio_num_t,int); int rtc_io_number_get(gpio_num_t);}',
            "#define ESP_PD_DOMAIN_RTC_PERIPH ((esp_sleep_pd_domain_t)0)",
        ]
    if r["family"] == "BluetoothSerial":
        extra += ["#define CONFIG_BT_SPP_ENABLED 1"]
    if r["family"] == "ESP_SR":
        extra += [
            "#define CONFIG_IDF_TARGET_ESP32S3 1",
            "#define CONFIG_USE_MULTINET 1",
        ]
    if f.stem == "CameraWebServer":
        flags += [
            "-I" + str(k)
            for k in sorted(
                (LIBS / "esp32s3/include/espressif__esp32-camera").glob("*/include")
            )
        ]
    (d / "virtual.h").write_text("\n".join(extra) + "\n")
    flags += ["-include", str(d / "virtual.h")]
    inc = [SDK / "cores/esp32", SDK / "variants" / chip] + sorted(
        (SDK / "libraries").glob("*/src")
    )
    cmd = [
        P + "g++",
        "@" + str(lib / "flags/cpp_flags"),
        "@" + str(lib / "flags/defines"),
        "-iprefix",
        str(lib / "include") + "/",
        "@" + str(lib / "flags/includes"),
        "-I" + str(lib / "dio_qspi/include"),
        *["-I" + str(k) for k in inc],
        "-DARDUINO_ARCH_ESP32",
        "-DARDUINO=10819",
        "-DESP32=ESP32",
        "-DCORE_DEBUG_LEVEL=0",
        "-DF_CPU=160000000L",
        '-DARDUINO_BOARD="' + chip + '"',
        '-DARDUINO_VARIANT="' + chip + '"',
        "-include",
        "Arduino.h",
        *flags,
        "-march=rv32im",
        "-mabi=ilp32",
        "-mno-relax",
        "-mstrict-align",
        "-fno-stack-protector",
        "-fexceptions" if b"catch (" in b else "-fno-exceptions",
        "-Os",
        "-g0",
        "-ffile-prefix-map=" + str(SDK) + "=/arduino",
        "-x",
        "c++",
        "-c",
        str(f),
        "-o",
        "sketch.o",
    ]
    # Sketch 93 embeds __DATE__ and __TIME__ in a read-only string.
    # Reproduce the original compiler's Dec 19 2026 20:10:25 timestamp in UTC.
    env = dict(os.environ, SOURCE_DATE_EPOCH="1797711025", TZ="UTC")
    return f, chip, cmd, d, env


def build(i):
    f, chip, cmd, d, env = compile_input(i, OUT)
    p = subprocess.run(cmd, cwd=d, capture_output=True, text=True, env=env)
    (d / "log").write_text(p.stderr)
    (d / "profile").write_text(chip)
    print(
        i,
        f.stem,
        (
            "ok"
            if not p.returncode
            else next(
                (l for l in p.stderr.splitlines() if "error:" in l), p.stderr[:150]
            ).split("error:")[-1][:120]
        ),
        flush=True,
    )
    return not p.returncode


def select(arg):
    if arg in ("dev", "held", "all"):
        return [i for i, r in enumerate(ROWS, 1) if arg == "all" or r["split"] == arg]
    return [int(i) for i in arg.split(",")]


if __name__ == "__main__":
    with cf.ThreadPoolExecutor(5) as pool:
        if not all(list(pool.map(build, select(sys.argv[1])))):
            sys.exit(1)
