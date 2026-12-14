import PortClockCopy
import PortLaneActualDeadline

/-! A charged post-clock chart with the original normalized store,
physical record table, preserved signed bank and exact sample order. -/
namespace PortClockShift
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart
open ParityPrice (Lex half)
open ParityGuard (Role move Closed)
open PortIndexPacket (price)
open PortLaunch.Records (ptr base)
open TensorBlocks (Table)
open StencilPort (header)
open PortRoster (Layout Roster)
open PortRecordStart (classAt original roles output Payload)
open PortScanArena (Arena Protected Masked)
open PortRecordBank (Trees)
open PortLaneColdLaunch (Init)
open PortLaneActual (task)
open PortScanRecovered (roster pool labels)
open PortWalkPath (Prepared)
open PortFreshBank (Session)
open PortLaunch (desk frontline)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {x y z m v w : Ctrl F P} {t : Table} {trees : Trees} {D : Job F P} {cost : Cmd}
  {prior : PortRosterBootPC.Ready t cost D x} {δ : Lex P} {e : Nat×Nat}

abbrev chosenTime (prior : PortRosterBootPC.Ready t cost D x) (e : Nat×Nat) :=
  half D.sc (FiveScan.due (task prior) e)

structure Chart (prior : PortRosterBootPC.Ready t cost D x) (δ : Lex P) (y : Ctrl F P) : Prop where
  arena : Arena t D.u (x.index 2) y
  signed : Signed D y
  payload : Payload y (base t D) (x.index 2) (shifted (task prior) δ)
  pointer : y.index 23=base t D
  active : Prepared t D.u D.d (labels D) prior.toSorted.log (PortScanRecovered.start D) y
    (roster D) (prior.toSorted.sample.s.tick δ) (pool x t D) prior.opened.schedule.record
  dim : y.index 1=D.N
  time : price y 12=δ
  read : PortClass.Start y (4*D.u.n) (roles t D.u) (extent t D.u) (output t D.u)
    (original D) (classAt (original D))

theorem timeExact (won : (FiveScan.run (task prior)).winner=some e) :
    prior.toSorted.sample.timed D.sc=some (chosenTime prior e) := by
  change (FiveScanFast.run (task prior)).1.time.map (half D.sc)=_
  rw [(FiveScanFast.agree _).1,wonAt won];rfl

theorem allLabels (prior : PortRosterBootPC.Ready t cost D x) :
    ∀ i∈(task prior).xs,i<4*D.u.n := by
  intro i m
  obtain ⟨_,a,b⟩ := PortLaunch.canonicalAxes D
  have eq := (a.append b).mem_iff.mp m
  have hi := List.mem_range.mp ((PortLaunch.partition D).mem_iff.mpr eq)
  have := D.m
  unfold PortController.span at hi
  omega

theorem clockCode (prior : PortRosterBootPC.Ready t cost D x) :
    ∀ i,i<4*D.u.n → classAt (original D) i=code ((task prior).g.role i) := by
  intro i m
  have eq : classAt (original D) i=PortClass.encode (task prior) i :=
    (PortClass.initialBits prior.toSorted i m).symm
  rw [eq,PortClass.encode]
  cases (task prior).g.role i <;> rfl

theorem retained (p : Init (2*D.N) prior y trees) (g : Protected t D.u (x.index 2) y z)
    (tape : ∀ i,128≤i → i<x.index 2 → z.index i=y.index i) :
    Payload z (base t D) (x.index 2) (task prior) := by
  let h := p.1.heap.words
  refine ⟨h.small,?_⟩
  intro i m
  have lo : 128≤ptr (base t D) i :=
    (p.1.inverted (List.mem_map.mpr ⟨i,m,rfl⟩)).1
  have hi := (h.small _ m).2
  unfold PortLaunch.Records.Item
  rw [tape _ lo (by omega),tape _ (by omega) hi,g.val _ (by omega) (by omega),g.val _ (by omega) hi]
  exact h.read _ m

theorem Stable.protection (a : Stable z v) (wide : 128≤header t) (D : Job F P) (R : Nat) :
    Protected t D.u R z v :=
  ⟨fun i h _ _=>a.keep _ (by omega),fun i _=>congrFun a.field i,
    fun i _ _=>congrFun a.val i,a.res⟩

theorem Chart.ordered (δ : Lex P) (prior : PortRosterBootPC.Ready t cost D x) :
    shifted (task prior) δ=(prior.toSorted.sample.s.tick δ).desk.ordered
      none prior.toSorted.sample.R prior.toSorted.sample.C := rfl

#print axioms timeExact
#print axioms allLabels
#print axioms clockCode
#print axioms retained
#print axioms Stable.protection
#print axioms Chart.ordered

end PortClockShift
