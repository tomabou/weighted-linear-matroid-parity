import BoardPageBirth
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityBud ParityConnectGate ParityPeelPass
  ForestLine.Executable
open ForestLine (Touch)
open Reopen Reopen.Gauge Reopen.Gauge.Heritage Reopen.Gauge.Mixed
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7100
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w : Books P}
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {h : Harvest F P}
  {k l i j x y : Nat} {L : List Nat}

open PortPivot ParityLayout ParityBridge
open Slice (HasPage RealPages RealPaths ChildPaths)
open ParityGuard ParitySenderTrack
open SinglePortStart PortController
open Reopen.Gauge.Stack (extend)
variable {r b t : Nat} {c : Cutout} {z : Frontline F P}
namespace Archive


variable (prior : Archive u s w routes storage)
include prior
theorem folded (h : Station sc u s w)
    (top : Topology w) (period : Season s w)
    (hit : s.desk.meet=some (x,y)) (fork : Fork h.armed.ready.live.family x y c)
    (st : s.desk.s.before c=some r) (fr : s.desk.shelf.Fresh (s.desk.tag c t b))
    (post : Station sc u (bindWord s c t b) (w.folder s.desk c t b))
    (cab : Cabinet (bindWord s c t b) (w.folder s.desk c t b)) :
    Archive u (bindWord s c t b) (w.folder s.desk c t b)
      (extend s.desk w c routes)
      (addVolumes w storage (signedInscribe s.desk s.mark c t (indexWords s w storage))) := by
  have paid := period.atMeet h.armed.ready.live hit
  have lib := prior.main.folded h top period hit fork fr
  apply maintained (Frame.live h) fork st fr prior.real post cab (fun _ m _=>paid _ m) lib
  intro same
  obtain ⟨_,mask,_,stem⟩ := w.pushNew st fr
  have data := prior.main.shoulder h top period hit fork st fr same
  apply Slice.tracked (L:=addVolumes w storage
    (signedInscribe s.desk s.mark c t (indexWords s w storage))
      (Desk.spare w.cs) (s.desk.s.mouth c))
  unfold Slice.At
  rw [mask,stem]
  exact data

theorem forced (h : Turnstile sc u s w) (signal : BoardCalendar.Signal s.desk x y)
    (fork : Fork h.corner.family x y c) (st : s.desk.s.before c=some r)
    (other : ParityGuard.Outside s.desk.s.g x y)
    (fr : s.desk.shelf.Fresh (s.desk.tag c t b)) (paid : UnderPaid s w c)
    (post : Station sc u (latch s c t b) (w.folder s.desk c t b))
    (cab : Cabinet (latch s c t b) (w.folder s.desk c t b)) :
    Archive u (latch s c t b) (w.folder s.desk c t b)
      (extend s.desk w c routes)
      (addVolumes w storage (signedInscribe s.desk s.mark c t (indexWords s w storage))) := by
  apply maintained (Frame.hot h) fork st fr prior.real post cab paid
    (prior.main.forced h signal fork st other fr paid)
  intro same
  obtain ⟨_,mask,_,stem⟩ := w.pushNew st fr
  have data := prior.main.hotShoulder h signal fork st other fr paid same
  apply Slice.tracked (L:=signedInscribe s.desk s.mark c t
    (indexWords s w storage) (s.desk.s.mouth c))
  unfold Slice.At
  rw [mask,stem]
  exact data

end Archive

#print axioms Archive.folded
#print axioms Archive.forced
end PortChart.Exit
