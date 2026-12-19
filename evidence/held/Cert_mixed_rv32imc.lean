-- RV32IMC. ELF SHA-256 b07eb3de5797c871cdaa313ae932fb6f81a3344305d0d0509d04c6cf960f1966  file offset 4096
import RV2Lean.Rules

open Machine.RiscV RV2Lean
namespace Cert_mixed_rv32imc
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def image : C.Image where
  base := 0x42010000
  entry := 0x42010000
  text := [
    .full (0x37, 0x86, 0x37, 0x9e),
    .full (0x13, 0x06, 0x16, 0x9b),
    .full (0x33, 0x05, 0xc5, 0x02),
    .half 0x2e 0x95,
    .full (0x93, 0x55, 0x95, 0x01),
    .half 0x1e 0x05,
    .half 0x4d 0x8d,
    .half 0x82 0x80 ]

def blocks : C.Plan := [
    /- 42010000 lui 12, 648056 -/ (4, fun s => C.data 4 s (setReg s 12 (648056 * 4096))),
    /- 42010004 addi 12, 12, -1615 -/ (4, fun s => C.data 4 s (setReg s 12 (addImm (read s 12) (-1615)))),
    /- 42010008 mul 10, 10, 12 -/ (4, fun s => C.data 4 s (setReg s 10 ((read s 10) * (read s 12)))),
    /- 4201000c add 10, 10, 11 -/ (2, fun s => C.data 2 s (setReg s 10 ((read s 10) + (read s 11)))),
    /- 4201000e srli 11, 10, 25 -/ (4, fun s => C.data 4 s (setReg s 11 ((read s 10) / 2^25))),
    /- 42010012 slli 10, 10, 7 -/ (2, fun s => C.data 2 s (setReg s 10 ((read s 10) * 2^7))),
    /- 42010014 or 10, 10, 11 -/ (2, fun s => C.data 2 s (setReg s 10 ((read s 10) ||| (read s 11)))),
    /- 42010016 jalr 0, 1, 0 -/ (2, fun s => C.jumpTo s 2 0 (addr s 1 0 &&& 0xfffffffe)) ]

theorem checked : C.Valid image blocks := by
  apply C.validate [(4, .lui 12 648056), (4, .addi 12 12 (-1615)), (4, .mul 10 10 12), (2, .add 10 10 11), (4, .srli 11 10 25), (2, .slli 10 10 7), (2, .or 10 10 11), (2, .jalr 0 1 0)]
  · decide +kernel
  · rfl

def lifted (stop fuel : Nat) (s : State) : Outcome :=
  drive (C.dispatch image.base blocks) stop fuel s

theorem correspondence (stop fuel : Nat) (s : State) :
    drive (C.machine image) stop fuel s = lifted stop fuel s := by
  rw [C.specialize checked]
  rfl

end Cert_mixed_rv32imc

#print axioms Cert_mixed_rv32imc.correspondence
