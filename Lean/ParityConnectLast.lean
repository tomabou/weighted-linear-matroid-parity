import ParityConnect
import ParityFinish

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Derive the last-round certificate layout, choosing the enumeration
of active cuts to agree with the order of the two dummy tables. -/
namespace ParityConnectLast
open Lean.Grind ParityPeelPass ParityConnectGate ParityConnectSlots ParityConnectLabels
  ParityBud ParityBridge ParityBR ParityAugment ParityConnect ParityLayout ParityFinish
  ParitySolver ParityPenalty ParityDefect

variable {V K F P : Type} [Field F] [DecidableEq V] [IntModule P] [LE P] [LT P]
    [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {B N D E U W H L Z b₀ : List V} {old new : List K}
    {g : K → Gate V} {M K₀ : V → V → F} {G : Graph V} {f : ParityPD.Frame V}
    {A : V → V → F} {rs : List V} {sol rem input : Pairs V} {w : V × V → P}
    {d : ParityTight.Dual G (ParityNonzero.edge M (B++(D++U)) (N++(E++W))) K P}
    (z : Board d (ends sol) (ends rem) H L Z g old new)
    (keys : d.cs = old++new)

def binding (S : K → V → Bool) (g : K → Gate V) (X Y : List V) (k : K) :=
  let p := prepare S g X Y k
  (p.row, p.col)

include z keys
omit [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem closing (part : input.Perm (sol++rem))
    (lines : ∀ j ∈ d.cs, ∀ e ∈ input, d.S j e.1 = d.S j e.2)
    (prices : ∀ e ∈ input, ParityPivotDual.col (B++(D++U)) d.h e.1 +
      ParityPivotDual.col (B++(D++U)) d.h e.2 = w e) :
    ParityClose.Final d B D E U (old.map g) (reserved d.S g (L++U) (Z++W) new)
      input sol rem w (binding d.S g (L++U) (Z++W)) := by
  let ys := reserved d.S g (L++U) (Z++W) new
  let h := prepare d.S g (L++U) (Z++W)
  let t := binding d.S g (L++U) (Z++W)
  have allPairs : d.cs.map h = old.map g ++ ys := by
    rw [keys,List.map_append]
    exact congrArg (· ++ ys) (List.map_congr_left (fun _ hk => retained z.cuts hk))
  have rows : dr (d.cs.map t) = D++ys.map Gate.row := by
    have a : dr (d.cs.map t) = (d.cs.map h).map Gate.row := by
      simp only [dr,t,h,binding,List.map_map,Function.comp_def]
    rw [a,allPairs,List.map_append,z.rows]
  have cols : dc (d.cs.map t) = E++ys.map Gate.col := by
    have a : dc (d.cs.map t) = (d.cs.map h).map Gate.col := by
      simp only [dc,t,h,binding,List.map_map,Function.comp_def]
    rw [a,allPairs,List.map_append,z.cols]
  have distinct : (ends sol ++ ends rem ++ ends (d.cs.map t)).Nodup := by
    apply ((ParityLayout.split_dummy _).append_left _).nodup_iff.mp
    rw [rows,cols]
    have n := allAfter (relabel z)
    change ((ends sol++ends rem)++(D++E)++(U++W)++(ys.map Gate.col++ys.map Gate.row)).Nodup at n
    simp only [List.nodup_append,List.mem_append] at n ⊢
    grind
  have nd : d.cs.Nodup := by
    rw [keys]
    exact (order z.cuts).imp fun {i j} a e => a (by subst j; exact fun _ b => b)
  refine ⟨part,distinct,nd,rows,cols,?_,?_,?_,?_⟩
  · intro k hk
    exact ⟨h k,allPairs ▸ List.mem_map_of_mem hk,rfl⟩
  · exact fun j hj e he => lines j hj e (part.mem_iff.mpr he)
  · intro j hj k hk
    exact splitKey (carried (z.cuts.ports k (keys ▸ hk))) hj
  · exact fun e he => prices e (part.mem_iff.mpr he)

theorem ready {original padding : Pairs V} {pen : P} {k : Nat}
    (part : (original++padding).Perm (sol++rem))
    (lines : ∀ j ∈ d.cs, ∀ e ∈ original++padding, d.S j e.1 = d.S j e.2)
    (prices : ∀ e ∈ original++padding, ParityPivotDual.col (B++(D++U)) d.h e.1 +
      ParityPivotDual.col (B++(D++U)) d.h e.2 = extend padding w pen e)
    (base : Basis A rs B) (rep : Represents A rs B N (D++U) (E++W) M K₀)
    (r : Route G f (L++U) (Z++W)) (hr : rs.Nodup)
    (hist : Steps (original++padding) b₀ B k) (ap : AP1 B (L++Z) (original++padding)) :
    ∃ c : Candidate V F P K, Ready A rs original padding w pen b₀ (k+1) c :=
  ParityFinish.last d (plan z r) (closing z keys part lines prices) base rep r hr hist ap

#print axioms closing
#print axioms ready
end ParityConnectLast
