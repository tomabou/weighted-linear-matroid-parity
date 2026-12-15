import StencilPort

/-!
The cofinality threshold is freely increased at compile time. Thus all
fixed scratch words, including heap cursors and the scoreboard at 100..102,
lie strictly below the descriptor header. No additional tensor bound.
-/
namespace PortScanRecipe
open TensorBlocks (Table)
open RollKernel (Recipe)
open StencilPort (header)
variable {q e : Nat} {sh : TensorAVZ.Shape}

theorem select (L : Nat) (h : TensorSeedCast.Exact sh q e) (hq : 0<q)
    (room : 2*q+1≤e) (upper : e≤3*q) :
    ∃ a : Recipe sh q e, L≤header a.tab := by
  obtain ⟨C,get⟩ := h
  obtain ⟨t,shape,big,⟨unit,cert⟩,rank⟩ := get (max L (2^(2*q)*max 1 C))
  have cap := Nat.le_trans (Nat.le_max_right _ _) big
  have lo := Nat.le_trans (Nat.le_max_left _ _) big
  have bound := TensorLoopPrice.doubling hq room t.wide cap rank
  refine ⟨⟨t,shape,unit,cert,bound,hq,upper⟩,?_⟩
  change L≤header t
  have a := Nat.le_mul_of_pos_right t.d t.thin
  unfold header RollRowRoute.fence RollRowRoute.bank RollRoute.base RollBlocks.area
  omega

def Ready {sh q e} (a : Recipe sh q e) : Prop := 128≤header a.tab

theorem room {a : Recipe sh q e} (h : Ready a) : 102<header a.tab := by
  unfold Ready at h
  omega

#print axioms select
#print axioms room
end PortScanRecipe
