import PortChartPositionReentry
import BoardDouble
import BoardGaugeSigns
import PortWordReserve

/-! The reset after the repaired augmentation supplies every signed
search startup invariant. The negative word bank starts empty because
every marked roster starts idle; the intrinsic charts are already
retained on all named cuts. -/
namespace PortChart.Exit.Reopen.Gauge
open Lean.Grind ParityCode ParityPrice ForestLine.Executable Heritage
open PortController (grand)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {s : Frontline F P} {w : Books P}
  {h : Harvest F P} {g : Tray F} {origin : Lex P} {routes : MapBook}

theorem stageWordReserve (xs : Nat→List Nat) :
    WordReserve u (stage u g w origin routes) w xs := by
  intro i b can mark off
  change decide (role u g w routes i=.plus)=true at can
  have plus := decide_eq_true_eq.mp can
  have bare := (Reopen.plus.mp plus).1
  change marker u w (block u w i)=some b at mark
  rw [Reopen.block,bare] at mark
  have n := (Reopen.plus.mp plus).2.1
  simp [marker] at mark
  exact False.elim (Nat.not_le_of_gt n mark.1.1)

theorem stageClear : Sweeper.Clear (stage u g w origin routes) := by
  intro i r impossible
  exact nomatch impossible.2.1

structure RestartReady (sc : Scalars P) (u : Input F P) (s : Frontline F P) (w : Books P)
    (routes : MapBook) : Prop where
  mounted : Mounted sc u s w
  price : Roots sc u s
  clear : Sweeper.Clear s
  font : Station.Typeface u s.desk
  backed : Station.Backed sc u s w routes
  words : WordReserve u s w (fun _=>[])
  positioned : PositionedAll sc u s.desk.shelf w
  settled : ∀k∈w.cs,Settled sc u s.desk.shelf w routes k
  paid : w.paidAll

theorem Reentered.ready (r : Reentered sc u s w h routes)
    (both : Double (post h routes) (reserve h.board)) :
    RestartReady sc u
      (stage u (post h routes) (reserve h.board) h.front.desk.s.origin (nextRoutes h routes))
      (reserve h.board) (nextRoutes h routes) := by
  have v := r.tour.vault
  refine ⟨⟨r.station,r.free,⟨⟨v.top,v.secure⟩,Double.reserve both,?_,?_⟩⟩,r.roots,stageClear,
    ⟨r.labels.labels,r.labels.sign,r.labels.owner⟩,fun k mk _ _ _=>r.finished k mk,
    stageWordReserve _,positionedReentry r.source r.busy r.entries r.positions,r.finished,v.strict⟩
  · intro i _
    exact Std.le_refl _
  intro k mk _ _ _ _
  exact v.strict k mk

#print axioms stageWordReserve
#print axioms Reentered.ready
end PortChart.Exit.Reopen.Gauge
