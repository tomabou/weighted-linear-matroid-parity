import PortChartRoundDefence
import PortChartGaugeCarry
import PortChartPositionCarry
import BoardChronicleLineage
/-! A signed pre-clock sweep. Only strict slacks may be edited.
In particular, a pending negative unit does not need to be projected. -/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable
open ParityDefect (defect)
open ParityBridge (Basis)
open PortPivot (normalized)
open Reopen Reopen.Gauge Reopen.Gauge.Heritage Reopen.Gauge.Mixed
open PortController (span)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
set_option maxRecDepth 7000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w : Books P}
  {xs routes : Nat→List Nat} {h : Harvest F P} {i j : Nat} {storage : Nat→Nat→List Nat}
variable {z : Frontline F P} {b : Books P} {k t d : Nat} {δ : Lex P}
open ParityGuard (Closed)
open ParityGuard ParityBud ParitySenderTrack BoardCalendar
open Station (forgetKey)
variable {l : Log F P} {q : Pocket F P} {r : Nat} {c : Cutout}

open Sweeper (Pass Clear sweep order)
open Chronicle
open PortController (grand)
variable {L:List Nat} {D E:PortLedger.Record} {label tag:Nat→Nat}


theorem Sweeper.Pass.fixedClosed (trail:Pass sc u w s L z)
    (closed:Closed s.desk.s.g s.desk.shelf.M) : Closed z.desk.s.g z.desk.shelf.M := by
  induction trail with
  | stop => exact closed
  | more v _ ih =>
    apply ih
    cases v with
    | skip => exact closed
    | @edit r h p key =>
      intro x y out contact eq
      exact (p.fixed h.armed.ready.live out eq).trans (closed x y out contact eq)

theorem Sweeper.Pass.reserved (trail:Pass sc u w s L z)
    (old:Reserve s.desk s.mark w) : Reserve z.desk z.mark w := by
  induction trail with
  | stop => exact old
  | more v _ ih =>
    apply ih
    cases v with
    | skip => exact old
    | @edit r h p key =>
      have dead := receiverMinus h.armed.ready.live p.plus p.parent
      exact old.atOther h.escrow.toNetwork (op:=Desk.clearOp _ _ r) rfl rfl key
        dead (fun _ _=>rfl)

theorem Sweeper.Pass.savedBoth (trail:Pass sc u w s L z)
    (old:Double s.desk.shelf w) : Double z.desk.shelf w := by
  induction trail with
  | stop => exact old
  | more v _ ih =>
    apply ih
    cases v with
    | skip => exact old
    | edit h _ key => exact old.scrub h key

theorem Sweeper.Pass.sameSeal (trail:Pass sc u w s L z) (k:Nat) :
    Sealed z w k ↔ Sealed s w k := by
  unfold Sealed
  rw [trail.structural.1,trail.structural.2.1]

theorem Sweeper.Pass.wait (trail:Pass sc u w s L z) :
    z.desk.waiting=s.desk.waiting := by
  unfold Desk.waiting Desk.domain
  rw [trail.structural.1,trail.structural.2.2.2.1]

theorem Chronicle.Active.sweep (p:Active u s w D label) (trail:Pass sc u w s L z) :
    Active u z w D label :=
  ⟨p.hist,fun k m used=>(trail.sameSeal k).mpr (p.sealed k m used),p.ready⟩

theorem Defended.sweep (old:Defended s w) (trail:Pass sc u w s (order s) z) :
    Defended z w := by
  rcases old with paid|⟨i,j,f,marked⟩
  · exact .inl paid
  obtain ⟨eq,keys,_⟩ := trail.structural
  have left : z.desk.s.g.role i=.plus := by rw [eq];exact f.left
  have right : z.desk.s.g.role j=.plus := by rw [eq];exact f.right
  have tie : z.desk.s.g.h i+z.desk.s.g.h j=0 := by rw [eq];exact f.equal
  have top : z.desk.s.g.block i=z.desk.s.g.block j →
      ∃ d,z.mark (z.desk.s.g.block i)=some d ∧ z.desk.s.g.role d=.minus := by
    rw [eq,keys];exact marked
  refine .inr ⟨i,j,⟨left,right,tie,?_,fun no=>trail.after.2 _ _ left right no tie⟩,top⟩
  intro same parent prev k plus shared
  obtain ⟨d,key,minus⟩ := top same
  have origin : z.desk.s.prev (z.desk.s.g.block k)=some parent := by rw [shared,prev]
  have stamp : z.mark (z.desk.s.g.block k)=some d := by rw [shared,key]
  have facing := trail.after.1.armed.ready.active k parent plus origin
  rw [stamp] at facing
  have bad : d≠k := by rintro rfl;rw [minus] at plus;contradiction
  have entry : z.desk.s.entry k=d := facing.2.resolve_right (fun o=>bad o.1)
  exact trail.clear _ _ ⟨plus,origin,by rw [entry];exact stamp⟩

theorem Defended.season (old:Defended s w) (live:LivePrice s w) : Season s w := by
  rcases old with paid|⟨i,j,f,_⟩
  · exact Season.fromPaid paid
  exact live.toSeason ⟨i,j,f⟩

theorem RoundState.swept (a:RoundState sc u s w routes storage)
    (bar:Defended s w) (trail:Pass sc u w s (order s) z) :
    RoundState sc u z w routes storage := by
  have ⟨book,keys,_,axes,basis,_⟩:=trail.structural
  have stock:=a.mounted.stock
  have root:Roots sc u z:=by
    unfold Roots;rw [book,basis];exact a.roots
  have live:LivePrice z w := by
    unfold LivePrice Rising
    rw [book,keys];exact a.live
  have free:Free u z.desk z.mark:=by
    unfold Free;rw [book,basis,keys];exact a.mounted.free
  have top:Ceiling z.desk w:=by
    unfold Ceiling;rw [book,axes];exact stock.prior
  have real:Substantial z.desk z.mark w:=by
    unfold Substantial;rw [book,keys];exact stock.mass
  refine ⟨⟨⟨trail.after.1,free,trail.cabinet stock.cab,trail.reserved stock.vault,
    top,real⟩,a.even,root,⟨a.folios.correspon.pass trail,?_,Stack.swept a.folios.stored trail⟩,
    trail.savedBoth a.both,a.prior.sweep trail,a.escorts,(bar.sweep trail).season live⟩,live⟩
  intro k m
  obtain ⟨Z,v⟩:=a.folios.indexed k m
  exact ⟨Z,positionedPass v m trail⟩

#print axioms Sweeper.Pass.fixedClosed
#print axioms Sweeper.Pass.reserved
#print axioms Sweeper.Pass.savedBoth
#print axioms Sweeper.Pass.sameSeal
#print axioms Sweeper.Pass.wait
#print axioms Chronicle.Active.sweep
#print axioms Defended.sweep
#print axioms Defended.season
#print axioms RoundState.swept
end PortChart.Exit
