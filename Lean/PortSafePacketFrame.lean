import PortIndexPacketAll
import PortLaneDeterminism

/-! Join the high-owner frame and provenance lemmas on the same
deterministic RAM execution. No extra physical run is billed. -/
namespace PortSafePacketFrame
open Lean.Grind PortChart ParityCode
open FiveScanIndex (Tree extract depth)
open PortIndexFootprint (Safe)
open PortIndexSafeLoop (Entered)
open PortIndexPacket (program deadline)
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {x : Ctrl F P}

theorem run {t : Tree Nat Nat} {cutoff k : Nat} {f : Nat → Nat} {foot : Nat → Prop}
    (sender : Nat) (direct : Bool) (en : Entered foot cutoff k f t [] x)
    (good : FiveScanIndex.Good f t) (alloc : x.index 60=cutoff) (top : x.index 93=x.index 87)
    (room : cutoff+4*depth t≤x.index 87) (ptr : 100≤sender) (inArena : sender<cutoff)
    (source : 100≤x.index sender)
    (fresh : ∀ i, cutoff≤i → i<cutoff+4*depth t → foot i) :
    ∃ y, Runs sc u (program sender direct) x y (80*depth t+16) ∧
      y.index 83=(extract f k t).1.getD 0 ∧
      (∃ more≤4*depth t, y.index 60=cutoff+more ∧
        Safe foot (cutoff+more) f y.index (extract f k t).2 (y.index 86)) ∧
      (∀ j, (extract f k t).1=some j → PortIndexThreshold.limit y=deadline x (x.index sender) j direct) ∧
      (∀ i, i<50 ∨ 100≤i ∧ (i<cutoff ∨ x.index 87+2*depth t≤i) → y.index i=x.index i) ∧
      (∀ i, i≠8 → i≠9 → y.value i=x.value i) ∧ y.field=x.field ∧ y.result=x.result ∧ y.index 87=x.index 87 := by
  have tr : PortIndexLoop.Stack cutoff f x.index [] (x.index 93) := .nil en.trail.room
  let entry : PortIndexLoop.Entered cutoff k f t [] x :=
    ⟨en.hi,en.cur.resident,tr,en.forbid,en.zero,en.one,en.answer,en.tail⟩
  obtain ⟨y,a,seen,new,price,_,weights,field,result,floorFinal⟩ :=
    PortIndexSafePacket.runWithFrame (sc:=sc) (u:=u) sender direct en good alloc top room ptr inArena source fresh
  obtain ⟨z,b,_,_,_,fixed,_,_,_⟩ :=
    PortIndexPacketAll.runWithFrame (sc:=sc) (u:=u) sender direct entry good alloc top room ptr inArena source
  have stateEq := PortLaneDeterminism.done a b
  have tapeEq := congrArg (fun q : Ctrl F P => q.index) stateEq
  have agree : y.index=z.index := tapeEq
  exact ⟨y,a,seen,new,price,(fun i hi => (congrFun agree i).trans (fixed i hi)),weights,field,result,floorFinal⟩

#print axioms run
end PortSafePacketFrame
