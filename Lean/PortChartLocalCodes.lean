import PortChartGaugeSettled
import PortChartRebase

/-! A local dictionary is constructed from actual signed subset
witnesses and distinct doubled heights, for a nested cut as well
as a maximal cut. No assumption on a future path or search event. -/
namespace PortChart.Exit.Reopen.Gauge
open Lean.Grind ParityCode ParityPrice ForestChain
open ForestLine.Executable
open PortController (grand)
open ParityPriceRead (Enc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1700000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {g : Tray F} {B : List Nat} {w : Books P}
  {routes : Nat→List Nat} {k : Nat}

theorem Local.ofSignatures
    (inner : ∀ i∈routes k,w.sets k i=true) (occupied : ∃ i,i∈routes k)
    (distinct : ∀ i∈routes k,∀ j∈routes k,(H w i).aux=(H w j).aux → i=j)
    (sig : ∀ i∈routes k,∃ f,
      Good (List.range (grand u)) (ForestLine.coeff B) (place w k) f ∧
      Enc sc (H w i-start w k) (ParityRoute.code f (List.range (grand u)))) :
    Local sc u B w routes k := by
  classical
  let tag := fun i => if m : i∈routes k then Classical.choose (sig i m) else fun _=>0
  have data (i : Nat) (m : i∈routes k) :
      Good (List.range (grand u)) (ForestLine.coeff B) (place w k) (tag i) ∧
      Enc sc (H w i-start w k) (ParityRoute.code (tag i) (List.range (grand u))) := by
    dsimp only [tag]
    rw [dite_eq_left m]
    exact Classical.choose_spec (sig i m)
  have sep (i j : Nat) (hi : i∈routes k) (hj : j∈routes k) (e : ∀ d,tag i d=tag j d) : i=j := by
    have a := (data i hi).2
    have b := (data j hj).2
    unfold Enc at a b
    rw [funext e,←b] at a
    change (H w i).aux - _ + ((H w i).aux - _) = (H w j).aux - _ + ((H w j).aux - _) at a
    apply distinct i hi j hj
    grind
  exact ⟨inner,occupied,⟨⟨fun i=>i∈routes k,tag,fun i m=>(data i m).1.foot,sep⟩,
    fun _=>Iff.rfl,fun i m=>(data i m).1,fun i m=>(data i m).2⟩⟩

theorem Settled.ofSignatures
    (inner : ∀ i∈routes k,w.sets k i=true) (occupied : ∃ i,i∈routes k)
    (distinct : ∀ i∈routes k,∀ j∈routes k,(H w i).aux=(H w j).aux → i=j)
    (sig : ∀ i∈routes k,∃ f,
      Good (List.range (grand u)) (ForestLine.coeff g.B) (place w k) f ∧
      Enc sc (H w i-start w k) (ParityRoute.code f (List.range (grand u))))
    (cover : ∀ i,w.sets k i=true → exposed g w k i → i∈routes k) :
    Settled sc u g w routes k :=
  ⟨Local.ofSignatures inner occupied distinct sig,cover⟩

#print axioms Local.ofSignatures
#print axioms Settled.ofSignatures
end PortChart.Exit.Reopen.Gauge
