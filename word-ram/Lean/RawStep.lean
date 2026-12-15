import NextScan
import ParityImmSample

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Executable rescan on the actual finite axes after a singleton fold.
No chart, graph, integer digit decoder, or proof object is evaluated. -/
namespace RawStep
open Lean.Grind ParityCode ParityPrice ParityPriceMotion ParityPricePlain ParityGrowthSolve
  ParityBud ParityCollision ImmReady ImmBuild ParityGuard ImmPanel ImmRun

variable {F P : Type} (u : Input F P) [Field F] [IntModule P] [LE P] [DecidableEq F]
  (t : ParityInit.Table Nat F) (z : Result P) (y : ImmRun.Move F P)

def indices := t.B ++ ([row u t (ImmData.parent z)] ++ []) ++
    (t.N ++ ([col u t (ImmData.parent z)] ++ []))

def frame : Frame Nat Nat (Lex P) :=
  let g := ImmData.gate z
  let a := ImmData.child z
  let b := front u t z (ImmData.parent z) g a
  { b with h := ParityProgressWitness.height (ImmDual.sets S (T u) g a) (g/2 :: cuts u t) y.h y.q }

variable [DecidableEq P] [DecidableLE P]
def inspect := NextScan.run (frame u t z y) y.M (indices u t z)

def chain (sc : Scalars P) :=
  match ParityEncounter.run u sc with
  | .merge s k =>
    if ParityGrowthFork.immediate k then
      (perform u sc s k).bind fun m => (inspect u s k m).map (fun ij => (m,ij))
    else none
  | _ => none

def sample :=
  let u := ParityRawExample.small true
  let sc := ParityRapidExample.half
  match ParityEncounter.run u sc with
  | .merge s k =>
    (chain u sc).map fun (m,(i,j)) =>
      let f := frame u s k m
      (i,j,decide (f.role i = Role.plus),decide (f.role j = Role.plus),
        ParityRaw.base u k.forest i, ParityRaw.base u k.forest j, m.M i j)
  | _ => none

set_option maxRecDepth 30000
set_option maxHeartbeats 5500000
set_option synthInstance.maxSize 2048
theorem exampleB : sample = some (4,11,true,false,2,5,1) := by decide +kernel
#print axioms exampleB
end RawStep
