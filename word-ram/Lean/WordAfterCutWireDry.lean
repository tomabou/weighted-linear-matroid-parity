import WordAfterCutAutoDry
import WordReleaseLift
namespace WordRAM.Native.Flow
open RollKernel (Recipe)
open WordRAM.Native.Consult.Track.Flow.Fuse
set_option maxRecDepth 15000
set_option maxHeartbeats 1600000
variable {k:Nat}

theorem Dry.wireArm (a:Recipe .rect (2*k) (4*k+1)) (job:WordField.Painter.Job) (p ret:Nat):
    Dry (Wire.armAt a job p ret):=
  (Dry.place _ _ _).cat ((Dry.place _ _ _).cat (Dry.place _ _ _))

theorem Dry.wireRim (a:Recipe .rect (2*k) (4*k+1)) (side:Bool) (p ret:Nat):
    Dry (Wire.rimAt a side p ret):=Dry.cat (byScan rfl) (Dry.place _ _ _)

theorem Dry.wireFetch (a:Recipe .rect (2*k) (4*k+1)) (side:Bool) (p ret:Nat):
    Dry (Wire.fetchKeyAt a side p ret):=
  (Dry.place _ _ _).cat (Dry.wireArm _ _ _ _)

theorem Dry.wireCut (a:Recipe .rect (2*k) (4*k+1)) (p ret:Nat):
    Dry (Wire.cutAt a p ret):=by
  unfold Wire.cutAt
  dsimp only
  refine Dry.cat ?_ ((Dry.wireArm _ _ _ _).cat
    ((Dry.wireRim _ _ _ _).cat (Dry.wireRim _ _ _ _)))
  unfold RootBind.body
  exact (Dry.weave _ _).cat (byScan rfl)

theorem Dry.wireLift (a:Recipe .rect (2*k) (4*k+1)) (p ret:Nat):
    Dry (Wire.liftAt a p ret):=by
  unfold Wire.liftAt
  dsimp only
  refine Dry.cat (byScan rfl) (Dry.cat ?_ ((Dry.wireFetch _ _ _ _).cat (Dry.wireFetch _ _ _ _)))
  unfold Bind.body
  exact (Dry.weave _ _).cat (byScan rfl)

#print axioms Dry.wireCut
#print axioms Dry.wireLift
end WordRAM.Native.Flow
