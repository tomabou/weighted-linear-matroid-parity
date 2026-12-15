import PortChartRoundEvent
import PortLibraryRead
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
open Reopen.Gauge.Stack (birth extend retained)
open Sweeper (Pass order sweep)
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {s z : Frontline F P} {w : Books P}
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {i j k d t b x y r : Nat}
  {δ:Lex P} {xs : List Nat} {c : Cutout}

/-- The converse roster inclusion. For a dormant axis, presence also
means that a discovery at any other available gate reactivates it. -/
def Mirror (s:Frontline F P) (w:Books P) (routes:Nat→List Nat) : Prop :=
  ∀ i b,i∈s.desk.shelf.axes→s.mark (s.desk.s.g.block i)=some b→i≠b→
    ∀ k∈w.cs,b=w.stalk k→i∈routes k→Exposed s.desk s.pool i

theorem Mirror.empty (e:w.cs=[]) : Mirror s w routes := by
  intro _ _ _ _ _ _ m;rw [e] at m;contradiction

namespace Mirror
variable (q:Mirror s w routes)
include q

theorem agrees (h:Station sc u s w) (p:Library u s w routes storage)
    (tag:s.mark (s.desk.s.g.block d)=some d) (plus:s.desk.s.g.role d=.plus) :
    ∃k∈w.cs,d=Reopen.bud w k ∧ ∀i∈s.desk.shelf.axes,
      s.desk.s.g.block i=s.desk.s.g.block d→i≠d→
      w.sets k i=true ∧ (s.desk.s.candidate i=true ↔ i∈routes k) := by
  obtain ⟨j,mj,which,area⟩:=h.ports.top _ _ tag
  have off:=(h.escrow.marks _ _ tag).2.2 _ mj
  have ne:=(h.escrow.own _ mj _ mj).mpr rfl
  have eq:d=w.stalk j:=by unfold Books.stalk;split <;> grind
  refine ⟨j,mj,eq,?_⟩
  intro i mi blk diff
  have mark:s.mark (s.desk.s.g.block i)=some d:=blk ▸ tag
  refine ⟨(area _ mi).mpr ⟨blk,diff⟩,fun a=>p.member i d (.inl a) mark diff j mj eq,?_⟩
  intro a
  exact (q i d mi mark diff j mj eq a).resolve_right
    (fun h₀=>h.armed.ready.live.idle i mi h₀.1 _ plus blk.symm)

theorem clock (δ:Lex P) :
    Mirror (s.shift δ) (w.tick s.desk s.mark δ) routes := q

theorem scrub (i r:Nat) :
    Mirror ⟨s.desk.scrub i r,s.mark,s.pool⟩ w routes := q

theorem scanned (trail:Pass sc u w s xs z) : Mirror z w routes := by
  obtain ⟨a,b,c,d,_⟩:=trail.structural
  unfold Mirror Exposed
  rw [a,b,c,d]
  exact q

theorem awake (h:Station sc u s w) (m:j∈s.desk.shelf.axes)
    (idle:s.desk.s.g.role j=.idle) (i:Nat) : Mirror (s.rising i j) w routes := by
  intro l a ml key ne k mk e inn
  have old:=q _ _ ml key ne _ mk e inn
  by_cases eq:s.desk.s.g.block l=s.desk.s.g.block j
  · have active:=Desk.Discovery.inside (p:=s.pool j) (x:=i) eq
    refine .inl (active.2.1.mpr ?_)
    rcases old with can|⟨_,site⟩
    · obtain ⟨x,sx,o⟩:=h.armed.ready.live.active _ can
      exact False.elim (h.armed.ready.live.idle _ m idle _ sx (o.trans eq))
    exact site _ m idle eq.symm
  have off:=Desk.Discovery.off (x:=i) (p:=s.pool j) eq
  rcases old with can|⟨oldRole,site⟩
  · exact .inl (off.2.1.trans can)
  refine .inr ⟨off.1.trans oldRole,?_⟩
  intro y my role b
  have byNe:s.desk.s.g.block y≠s.desk.s.g.block j:=fun e=>eq (Eq.trans (Eq.symm b) e)
  exact site y my ((Desk.Discovery.off (x:=i) (p:=s.pool j) byNe).1.symm.trans role) b

theorem swing (h:Station sc u s w) (plus:s.desk.s.g.role d=.plus) (r:Nat) :
    Mirror ⟨s.desk.swing d r,s.mark,s.pool⟩ w routes := by
  intro i b mi tag ne k mk eq inn
  rcases q i b mi tag ne k mk eq inn with can|⟨idle,site⟩
  · exact .inl can
  have outside:s.desk.s.g.block i≠s.desk.s.g.block d:=
    Ne.symm (h.armed.ready.live.idle i mi idle _ plus)
  refine .inr ⟨(Book.Turning.outside outside).trans idle,?_⟩
  intro y my role byEq
  have byNe:s.desk.s.g.block y≠s.desk.s.g.block d:=fun e=>outside (Eq.trans (Eq.symm byEq) e)
  exact site _ my ((Book.Turning.outside byNe).symm.trans role) byEq

end Mirror

#print axioms Mirror.agrees
#print axioms Mirror.awake
#print axioms Mirror.swing
#print axioms Mirror.scanned
end PortChart.Exit
