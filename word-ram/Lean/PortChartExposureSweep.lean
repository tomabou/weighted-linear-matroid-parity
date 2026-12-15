import PortChartPhysicalFace
import PortChartSweepEdits
import PortChartSweepSeason

/-! A pre-augmentation scrub cannot expose an old hidden interior
axis. The moved entry comes from a marked donor outside all old cuts;
a donor that is the old complementary bud would force the target
inside its very cut, ruling out the spurious exterior case. -/
namespace PortChart.Exit.Reopen.Gauge
open Lean.Grind ParityCode ParityPrice ParityProjection
open ForestLine.Executable 
open ForestLine (Touch)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {a : Desk F P} {mark : Nat→Option Nat} {w : Books P}
  {s z : Frontline F P} {k i j r y : Nat} {L : List Nat}

theorem exposedScrub (ports : Ports a mark w) (net : Network u a mark w)
    (live : a.LiveState sc) (positive : a.s.g.role y=.plus)
    (parent : a.s.prev (a.s.g.block y)=some r) (contact : Touch a.shelf.M r y)
    (marked : mark (a.s.g.block y)=some (a.s.entry y)) (mk : k∈w.cs)
    (inner : w.sets k i=true)
    (ex : exposed (a.scrub y r).shelf w k i) : exposed a.shelf w k i := by
  let d := a.s.entry y
  have dout : w.sets k d=false := (net.marks _ _ marked).2.2 _ mk
  have yy : y∈a.shelf.axes := (Shelf.places live.sparse contact).2
  have nt : y≠d := by
    intro eq
    exact (live.book.parent _ _ positive parent).2.2.1 ((congrArg a.s.g.role eq).symm.trans positive)
  have off : a.s.g.block r≠a.s.g.block y := by
    intro eq
    have lt := (live.book.parent _ _ positive parent).2.1
    rw [eq] at lt
    exact Nat.lt_irrefl _ lt
  have rOutside (target : w.sets k y=true) : cabin w k r=false := by
    apply Bool.eq_false_iff.mpr
    intro claim
    rcases cabin_iff.mp claim with i|i
    · exact off (net.loc.block k mk _ _ i target)
    have th : w.sets k (w.tip k)=true := (net.tipData mk).2
    have pair : a.s.g.block (bud w k)=a.s.g.block (w.tip k) := by
      have sm := net.inner k mk
      unfold bud Books.tip
      split <;> grind
    exact off ((congrArg a.s.g.block i).trans
      (pair.trans (net.loc.block k mk _ _ th target)))
  have recoverDonor (target : w.sets k y=false) (hit : Touch a.shelf.M i d) : exposed a.shelf w k i := by
    refine ⟨d,Bool.eq_false_iff.mpr ?_,hit⟩
    intro claim
    rcases cabin_iff.mp claim with i|i
    · exact Bool.false_ne_true (dout.symm.trans i)
    have z : d=(w.link k).1 ∨ d=(w.link k).2 := by
      rw [i]
      unfold bud
      split <;> first | exact .inl rfl | exact .inr rfl
    exact Bool.false_ne_true (target.symm.trans (ports.donor net mk marked yy nt z))
  rcases ex with ⟨j,jout,hit⟩
  by_cases old : Touch a.shelf.M i j
  · exact ⟨j,jout,old⟩
  have outside : w.sets k j=false :=
    Bool.eq_false_iff.mpr (fun m=>Bool.false_ne_true (jout.symm.trans (cabin_iff.mpr (.inl m))))
  rcases hit with ij|ji
  · have ne : (a.scrub y r).shelf.M i j≠a.shelf.M i j := fun eq=>old (.inl (eq ▸ ij))
    rcases Desk.scrubDiff ne with ⟨rfl,use⟩|⟨rfl,_⟩
    · exact recoverDonor outside (.inl use)
    exact ⟨r,rOutside inner,contact.symm⟩
  have ne : (a.scrub y r).shelf.M j i≠a.shelf.M j i := fun eq=>old (.inr (eq ▸ ji))
  rcases Desk.scrubDiff ne with ⟨rfl,_⟩|⟨rfl,use⟩
  · exact ⟨r,rOutside inner,contact.symm⟩
  exact recoverDonor outside (.inr use)

theorem exposedPass (trail : Sweeper.Pass sc u w s L z)
    (mk : k∈w.cs) (inn : w.sets k i=true)
    (ex : exposed z.desk.shelf w k i) : exposed s.desk.shelf w k i := by
  induction trail with
  | stop h calm => exact ex
  | more p _ ih =>
    have after := ih ex
    cases p with
    | skip h calm clear => exact after
    | edit h p own =>
      exact exposedScrub h.ports h.escrow.toNetwork h.armed.ready.live p.plus p.parent p.hit own mk inn after

#print axioms exposedScrub
#print axioms exposedPass
end PortChart.Exit.Reopen.Gauge
