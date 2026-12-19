-- RV32IMC. ELF SHA-256 a763a40e1b87953578b3dd1152785021dc795a157cbd8adb2053fcf846dbe0f9  file offset 4096
import RV2Lean.Rules

open Machine.RiscV RV2Lean
namespace Cert_digit_rv32imc
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def image : C.Image where
  base := 0x42010000
  entry := 0x42010000
  text := [
    .full (0xb7, 0xd5, 0xcc, 0xcc),
    .full (0x37, 0xa6, 0x99, 0x19),
    .full (0x93, 0x85, 0xd5, 0xcc),
    .full (0x13, 0x06, 0xa6, 0x99),
    .full (0x33, 0x35, 0xb5, 0x02),
    .half 0x0d 0x81,
    .full (0xb3, 0x35, 0xc5, 0x02),
    .half 0x29 0x46,
    .full (0xb3, 0x85, 0xc5, 0x02),
    .half 0x0d 0x8d,
    .half 0x82 0x80 ]

def blocks : C.Plan := [
    /- 42010000 lui 11, 838861 -/ (4, fun s => C.data 4 s (setReg s 11 (838861 * 4096))),
    /- 42010004 lui 12, 104858 -/ (4, fun s => C.data 4 s (setReg s 12 (104858 * 4096))),
    /- 42010008 addi 11, 11, -819 -/ (4, fun s => C.data 4 s (setReg s 11 (addImm (read s 11) (-819)))),
    /- 4201000c addi 12, 12, -1638 -/ (4, fun s => C.data 4 s (setReg s 12 (addImm (read s 12) (-1638)))),
    /- 42010010 mulhu 10, 10, 11 -/ (4, fun s => C.data 4 s (setReg s 10 (((read s 10) * (read s 11)) / 2^32))),
    /- 42010014 srli 10, 10, 3 -/ (2, fun s => C.data 2 s (setReg s 10 ((read s 10) / 2^3))),
    /- 42010016 mulhu 11, 10, 12 -/ (4, fun s => C.data 4 s (setReg s 11 (((read s 10) * (read s 12)) / 2^32))),
    /- 4201001a addi 12, 0, 10 -/ (2, fun s => C.data 2 s (setReg s 12 (addImm (read s 0) 10))),
    /- 4201001c mul 11, 11, 12 -/ (4, fun s => C.data 4 s (setReg s 11 ((read s 11) * (read s 12)))),
    /- 42010020 sub 10, 10, 11 -/ (2, fun s => C.data 2 s (setReg s 10 ((read s 10) + modulus - (read s 11)))),
    /- 42010022 jalr 0, 1, 0 -/ (2, fun s => C.jumpTo s 2 0 (addr s 1 0 &&& 0xfffffffe)) ]

theorem checked : C.Valid image blocks := by
  apply C.validate [(4, .lui 11 838861), (4, .lui 12 104858), (4, .addi 11 11 (-819)), (4, .addi 12 12 (-1638)), (4, .mulhu 10 10 11), (2, .srli 10 10 3), (4, .mulhu 11 10 12), (2, .addi 12 0 10), (4, .mul 11 11 12), (2, .sub 10 10 11), (2, .jalr 0 1 0)]
  · decide +kernel
  · rfl

def lifted (stop fuel : Nat) (s : State) : Outcome :=
  drive (C.dispatch image.base blocks) stop fuel s

theorem correspondence (stop fuel : Nat) (s : State) :
    drive (C.machine image) stop fuel s = lifted stop fuel s := by
  rw [C.specialize checked]
  rfl

end Cert_digit_rv32imc

#print axioms Cert_digit_rv32imc.correspondence
