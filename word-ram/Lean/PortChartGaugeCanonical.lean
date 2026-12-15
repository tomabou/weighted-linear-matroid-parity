import PortChartGaugeReindex
import PortChartAmbientAt

/-! The physical materialization target is precisely the simultaneous pivot, padded off the surviving axes. Neither dummy coordinate cancellation nor side changes are inferred from an arbitrary support matching. -/
namespace PortGauge
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun)
open PortPivot (Bid)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live Returned)

open StencilGaugeLane (flags)
open StencilClipLane (Bits)
open StencilPivotBuild (probe firstFee)
open PortChart.PriceBank (At ptrs read)
open StencilPivotWindow (ceiling bounds)
open StencilShearScalar (Preserve Saved)
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
namespace Reroll
variable {F P : Type} {u : Input F P} {t : Table} {d r : Nat} {x y z : Ctrl F P}
    {i j k n p : Nat} {ys : List Nat} {H : Nat→Bool} {rev : Bool} {s s₂ : Store F}
    {l : Nat} {a : Recipe .rect (2*l) (4*l+1)}

open PortChart.Replay (Untouched hop jumped hopRun)
open Seek (Query Ready Bank Cells)
variable {K A B J M N R E W : Nat} {q : Query P}

open Deck (Addresses Geometry)
open Cache (upper lower)
variable {S D L V U X T C : Nat} {rs cs xs : List Nat}

variable {rmap cmap : Nat→Nat} {dest : Nat} {mat : Nat→Nat→F}

open PortChart.Exit (Annotated rack rackRows rackCols pivotPositions)
open PortChart.SlotReplay (view)
open PortSlotBijection (slot)
open ForestLine.Executable (Proposal)
open StencilClipSpec (agrees)
open ParityPeelMixed (pad)
open PortPivotSeries (ambient Legal)
open StencilPivotQueue (Pairs)
variable {Q : Type} {G : ParityBR.Graph Nat} {R Z : List Nat}
    {S₀ : Labels} {b : Proposal F Q} {xs₀ : Pairs}

def restrict (N : Nat) (R : List Nat) (S : Labels) (i : Nat) :=
  if i∈R then slot S i else N

variable [Field F]

theorem padded
    (a : agrees mat (view S₀ (eval s)) R Z) (bound : ∀i∈R++Z,slot S₀ i<N)
    (outside : ∀i j,¬(i∈R ∧ j∈Z) → mat i j=0) :
    ∀i j,chart s N (restrict N R S₀) (restrict N Z S₀) i j=mat i j := by
  intro i j
  rw [chart,cell]
  by_cases h : i∈R ∧ j∈Z
  · have hi := bound _ (List.mem_append_left _ h.1)
    have hj := bound _ (List.mem_append_right _ h.2)
    rw [restrict,restrict,ite_eq_left h.1,ite_eq_left h.2,ite_eq_left ⟨hi,hj⟩]
    exact (a _ h.1 _ h.2).symm
  have no : ¬(restrict N R S₀ i<N ∧ restrict N Z S₀ j<N) := by
    intro m
    exact h ⟨by apply Classical.byContradiction;intro l;rw [restrict,ite_eq_right l] at m;omega,
      by apply Classical.byContradiction;intro l;rw [show restrict N Z S₀ j=N by rw [restrict,ite_eq_right l]] at m;omega⟩
  rw [ite_eq_right no,outside _ _ h]

variable [DecidableEq F] [IntModule Q] [LE Q] [LT Q]

omit [IntModule Q] [LE Q] [LT Q] in
theorem offRack (b : Proposal F Q) (i j : Nat)
    (h : ¬(i∈(rack b).rows ∧ j∈(rack b).cols)) :
    pad b.rows b.cols b.pivot i j=0 := by
  rw [pad,ite_eq_right (fun m=>h ⟨(rackRows b).mem_iff.mpr m.1,(rackCols b).mem_iff.mpr m.2⟩)]

theorem restored (a : Annotated b G)
    (room : ∀i∈b.src++(b.beforeCols++b.T),i<N)
    (installed : agrees (b.installed b.matching) mat b.src (b.beforeCols++b.T))
    (rp : (xs₀.map Prod.fst).Perm (b.X++b.C)) (cp : (xs₀.map Prod.snd).Perm (b.Y++b.T))
    (good : Legal N mat xs₀) (dense : eval s=ambient mat xs₀) :
    ∀i j,chart s N (restrict N (rack b).rows (pivotPositions b xs₀))
      (restrict N (rack b).cols (pivotPositions b xs₀)) i j=pad b.rows b.cols b.pivot i j := by
  obtain ⟨r,_,e⟩ := a.rawPivot room installed rp cp good
  rw [←dense] at r
  exact padded r e (offRack b)

variable [IntModule P] [LE P] [DecidableLE P]

theorem pivotRun (sc : Scalars P) (a : Annotated b G)
    (room : ∀i∈b.src++(b.beforeCols++b.T),i<physical u.n)
    (installed : agrees (b.installed b.matching) mat b.src (b.beforeCols++b.T))
    (rp : (xs₀.map Prod.fst).Perm (b.X++b.C)) (cp : (xs₀.map Prod.snd).Perm (b.Y++b.T))
    (good : Legal (physical u.n) mat xs₀) (dense : eval s=ambient mat xs₀)
    (live : Live t u s x)
    (maps : Maps x (physical u.n) (restrict (physical u.n) (rack b).rows (pivotPositions b xs₀))
      (restrict (physical u.n) (rack b).cols (pivotPositions b xs₀))) :
    ∃ y,Runs sc u (cmd t) x y (cost t u.n) ∧ Rebuilt t u x y (pad b.rows b.cols b.pivot) :=
  run sc live maps (fun i _ j _=>restored a room installed rp cp good dense i j)

#print axioms pivotRun
end Reroll
end PortGauge

