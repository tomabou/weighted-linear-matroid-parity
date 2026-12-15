import ParityRound
import ParityTerminal

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Closing a last successful augmentation. The price equation on real
lines is required only before the copies. The representation and both
support and dummy price conditions come from the same output. -/
namespace ParityClose
open Lean.Grind ParityBR ParityBridge ParityBud ParityPeelPass ParityPeelMixed
  ParityGateH ParityFixDual ParityAugPrice ParityLayout ParityTerminal
  ParityRound ParityPivotDual
variable {V K F P R : Type} [Field F] [DecidableEq V] [IntModule P] [LE P] [LT P]
  [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {B N H D E U W L Z : List V} {M K₀ : V → V → F}
  {A : R → V → F} {rs : List R} {xs ys : List (Gate V)}
  {G : Graph V} {sup : V → V → Prop}
  (d : ParityTight.Dual G sup K P) {input sol rem : Pairs V}
  {t : K → V × V} {w : V × V → P}

omit [DecidableEq V] [LE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem charge (s : K → V → Bool) (q : K → P) (cs : List K) (k : K) (x y : V)
    (nd : cs.Nodup) (only : ∀ j ∈ cs, s j x ≠ s j y ↔ j = k) :
    (k ∈ cs → sep s q cs x y = q k) ∧ (k ∉ cs → sep s q cs x y = 0) := by
  induction cs with
  | nil => simp [sep]
  | cons i is ih =>
    obtain ⟨n,b⟩ := List.nodup_cons.mp nd
    obtain ⟨h,g⟩ := ih b (fun j hj => only j (List.mem_cons_of_mem _ hj))
    have r := only i List.mem_cons_self
    rw [sep]
    by_cases e : i = k
    · subst i
      rw [if_neg (r.mpr rfl),g n]
      simp; grind
    · rw [if_pos (Classical.byContradiction (fun u => e (r.mp u)))]
      simp only [List.mem_cons]
      grind

structure Final (d : ParityTight.Dual G sup K P) (B D E U : List V)
    (xs ys : List (Gate V)) (input sol rem : Pairs V) (w : V × V → P) (t : K → V × V) : Prop where
  part : input.Perm (sol++rem)
  distinct : (ends sol ++ ends rem ++ ends (d.cs.map t)).Nodup
  nd : d.cs.Nodup
  rows : dr (d.cs.map t) = D++ys.map Gate.row
  cols : dc (d.cs.map t) = E++ys.map Gate.col
  listed : ∀ k ∈ d.cs, ∃ p ∈ xs++ys, t k = (p.row,p.col)
  reals : ∀ j ∈ d.cs, ∀ e ∈ sol++rem, d.S j e.1 = d.S j e.2
  dummy : ∀ j ∈ d.cs, ∀ k ∈ d.cs, (d.S j (t k).1 ≠ d.S j (t k).2 ↔ j = k)
  df1 : ∀ e ∈ sol++rem, col (B++(D++U)) d.h e.1 + col (B++(D++U)) d.h e.2 = w e

variable (z : Plan d M B N (ends sol) (ends rem) H D E U W L Z xs ys)
  (f : Final d B D E U xs ys input sol rem w t)
include z f

omit [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem real_price {h : V → P} {a : ParityInstall.Tags V} {m : V → V}
    (up : Updated d B N D E U W xs ys a m h) (e : V × V) (he : e ∈ sol++rem) :
    let u := col ((B++(D++U))++ys.map Gate.col) h
    u e.1 + u e.2 = w e := by
  intro u
  have same (i : V) (hi : i ∈ ends (sol++rem)) : u i = col (B++(D++U)) d.h i := by
    rw [ends_append] at hi
    have v := z.labels.live.mem_iff.mp hi
    have r : i ∈ (B++(D++U))++(N++(E++W)) := by simp only [List.mem_append] at v ⊢; grind
    have no : i ∉ ys.map Gate.col := by
      intro p
      rcases List.mem_append.mp v with t|t
      · exact (List.nodup_append.mp z.labels.before).2.2 i (by simp [t]) i p rfl
      · exact z.labels.sep i (by simp [t]) (List.mem_append.mpr (.inr p))
    simp [u,col,no,up.1 i r]
  rw [same _ (ParityTight.ends_iff.mpr ⟨e,he,.inl rfl⟩),
      same _ (ParityTight.ends_iff.mpr ⟨e,he,.inr rfl⟩),f.df1 _ he]

theorem certificate
    (o : Output d A rs M B N (ends sol) (ends rem) D E U W L Z xs ys) :
    Nonempty (Cert A rs input w sol K) := by
  obtain ⟨basis,m,mat,oo,sch,full,G₁,h,up,prod,chart,subs,now,ok,fin,done,K₂,repr⟩ := o
  let X := ends sol ++ (D++ys.map Gate.row)
  let Y := ends rem ++ (E++ys.map Gate.col)
  let u := col ((B++(D++U))++ys.map Gate.col) h
  let a := fun i => if i ∈ X then -u i else u i
  have row (i : V) (hi : i ∈ X) : a i = -u i := if_pos hi
  have column (j : V) (hj : j ∈ Y) : a j = u j :=
    if_neg (fun v => z.post j hj (List.mem_append.mpr (.inl v)))
  let out := run (current (ends sol) (ends rem) D E (ys.map Gate.row) (ys.map Gate.col) G₁) (program xs ys)
  refine ⟨⟨rem,d.cs,t,pad X Y out,K₂,f.part,f.distinct,basis,?_,a,d.q,d.S,f.nd,f.reals,
    f.dummy,d.nonneg,?_,?_,?_,?_⟩⟩
  · rw [f.rows,f.cols]; exact pad_rep repr
  · intro e he
    rw [row _ (List.mem_append.mpr (.inl (ParityTight.ends_iff.mpr ⟨e,he,.inl rfl⟩))),
      row _ (List.mem_append.mpr (.inl (ParityTight.ends_iff.mpr ⟨e,he,.inr rfl⟩)))]
    have eq : u e.1 + u e.2 = w e := real_price d z f up e (List.mem_append.mpr (.inl he))
    grind
  · intro e he
    rw [column _ (List.mem_append.mpr (.inl (ParityTight.ends_iff.mpr ⟨e,he,.inl rfl⟩))),
      column _ (List.mem_append.mpr (.inl (ParityTight.ends_iff.mpr ⟨e,he,.inr rfl⟩)))]
    exact real_price d z f up e (List.mem_append.mpr (.inr he))
  · intro i j ne
    unfold pad at ne
    split at ne
    · next h => rw [row _ h.1,column _ h.2]; exact fin _ _ ne
    · contradiction
  · intro k hk
    have i : (t k).1 ∈ X := by
      apply List.mem_append.mpr
      right; rw [←f.rows]
      exact List.mem_map.mpr ⟨t k,List.mem_map.mpr ⟨k,hk,rfl⟩,rfl⟩
    have j : (t k).2 ∈ Y := by
      apply List.mem_append.mpr
      right; rw [←f.cols]
      exact List.mem_map.mpr ⟨t k,List.mem_map.mpr ⟨k,hk,rfl⟩,rfl⟩
    rw [row _ i,column _ j]
    have price := (charge d.S d.q d.cs k (t k).1 (t k).2 f.nd (fun l hl => f.dummy l hl k hk)).1 hk
    obtain ⟨p,hp,key⟩ := f.listed k hk
    rw [←price,key]
    exact (up.2.2 p hp).symm

theorem minimum
    (o : Output d A rs M B N (ends sol) (ends rem) D E U W L Z xs ys) :
    Minimum A rs input w sol :=
  (certificate d z f o).elim minimum_of_certificate

#print axioms charge
#print axioms real_price
#print axioms certificate
#print axioms minimum
end ParityClose
