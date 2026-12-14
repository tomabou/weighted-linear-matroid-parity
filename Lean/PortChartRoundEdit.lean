import PortChartRoundState

/-! Equal-price edits are not free machine steps. Each selected edit
decreases the waiting-stock potential, including an unselected orientation
or either unary mode. Fusion accepts arbitrary fresh hardware labels. -/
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
variable {r : Nat} {c : Cutout}


variable (a : RoundState sc u s w routes storage)
include a

theorem RoundState.fuseAt (hit : s.desk.meet=some (i,j))
    (same : s.desk.ancestorAt i=s.desk.ancestorAt j)
    (fr : s.desk.shelf.Fresh (s.desk.tag (s.desk.indexedFork i j) t d)) :
    let v := s.fuseAt i j t d
    RoundState sc u v (w.fuse s i j t d) (Stack.update s w routes)
      (writeVolume s w t storage) ∧
      v.desk.shelf.B=s.desk.shelf.B ∧ v.desk.meet=none ∧
      v.desk.quota<s.desk.quota ∧ v.desk.stock<s.desk.stock := by
  have st:=a.mounted.st
  have stay:=a.mounted.free
  have stock:=a.mounted.stock
  have r:=st.armed.ready
  have post:=(st.fuseAt hit same fr).1
  have cab:=stock.cab.fuseAt st hit same fr
  let c:=s.desk.indexedFork i j
  have free : Free u (s.fuseAt i j t d).desk (s.fuseAt i j t d).mark := by
    change Free u ((s.desk.route s.mark c).apply s.desk c t d)
      ((s.desk.route s.mark c).next s.desk c d s.mark)
    cases s.desk.route s.mark c with
    | scrub | swing => exact stay
    | fuse =>
      exact stay.fold r.live st.escrow.toNetwork r.table r.side st.plain
        (r.live.forkRead hit same) (r.live.found hit).2.2 fr
  refine ⟨⟨⟨⟨post,free,⟨cab,stock.vault.fuseAt st hit same fr,stock.prior.fuseAt st hit same fr,
    stock.mass.fuseAt st hit same fr⟩⟩,a.even,a.roots.fuseAt st fr,
    a.folios.fuseAt st a.even stock.cab hit same fr,a.both.fuseAt st hit same fr,
    a.prior.fuseAt st stock.cab.top a.season hit same fr post cab,
    a.escorts.fuseAt st hit same fr,a.season.clip st hit same fr⟩,
    LivePrice.merge st a.season hit same _ _⟩,?_,(r.fuseAt hit same fr).2⟩
  change ((s.desk.route s.mark c).apply s.desk c t d).shelf.B=s.desk.shelf.B
  cases s.desk.route s.mark c with
  | fuse => exact (s.desk.shelf.basis _).1
  | scrub | swing => rfl

theorem RoundState.rise (no : s.desk.meet=none) (hit : s.desk.discover=some (i,j)) :
    RoundState sc u (s.rising i j) w routes storage ∧
      (s.rising i j).desk.shelf.B=s.desk.shelf.B ∧
      (s.rising i j).desk.stock<s.desk.stock := by
  have e : s.next=some (s.rising i j) := by simp [Frontline.next,no,hit]
  have step := a.next e
  rw [Books.next,Stack.update,updateVolume,writeVolume,no] at step
  exact ⟨step,rfl,(a.mounted.st.armed.rose no hit).2⟩

theorem RoundState.debit (e : s.next=some z) :
    RoundState sc u z (w.next s) (Stack.update s w routes) (updateVolume s w storage) ∧
    z.desk.shelf.B=s.desk.shelf.B ∧ z.desk.stock<s.desk.stock :=
  ⟨a.next e,a.nextBasis e,a.mounted.st.armed.ready.debit e⟩

#print axioms RoundState.fuseAt
#print axioms RoundState.rise
#print axioms RoundState.debit
end PortChart.Exit
