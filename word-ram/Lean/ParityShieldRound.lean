import ParityShield
import ParityShieldCarry

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
/-! Integration with the same actual pivot, price update and repair
list used by ParityRound.Output. -/
namespace ParityShieldRound
open Lean.Grind ParityPeelPass ParityPeelMixed ParityInsertAug ParityRank ParityInstall
  ParityShieldPass ParityShieldCarry ParityBud ParityAugPrice ParityRound ParityAugment
  ParityNonzero ParityFixDual ParityBridge ParitySelect

variable {V K F P R : Type} [Field F] [DecidableEq V] [IntModule P] [LE P] [LT P]
  {B N B' N' H D E U W L Z : List V} {M G₁ K₀ : V → V → F}
  {A : R → V → F} {rs : List R} {xs ys : List (Gate V)}
  {G : ParityBR.Graph V} {sup : V → V → Prop} {h : V → P} {i j : V} {J : K}
  {m : V → V} {a : Tags V}
  (d : ParityTight.Dual G sup K P)
  (z : Plan d M B N B' N' H D E U W L Z xs ys)
  (o : Only M (L++U) (Z++W) m)
  (sch : Schedule (L++U) (Z++W) m a ys)
  (full : Free (build a m M ys) ((L++U)++ys.map Gate.col) ((Z++W)++ys.map Gate.row))
  (prod : Product ((B++(D++U))++ys.map Gate.col) ((B'++(D++ys.map Gate.row))++W)
      (N'++(E++ys.map Gate.col)) (build a m M ys) G₁)
  (upd : Updated d B N D E U W xs ys a m h)
  (old : ∀ p ∈ xs, Guard M (B++(D++U)) (N++(E++W)) (sep d.S d.q d.cs) d.h p)

include z sch in
omit [DecidableEq V] in
theorem widen : Schedule (B++(D++U)) (N++(E++W)) m a ys where
  order := sch.order
  cols := z.fresh
  rows := fun p hp i => (off d z p hp).2 (List.mem_append.mpr (.inl i))
  key := sch.key
  mark := sch.mark
  fromRow := fun _ hp => (on_path d z).1 (sch.fromRow _ hp)
  cross := sch.cross

include z o sch full prod upd old in
theorem quiet :
    ∀ p ∈ xs, Quiet (current B' N' D E (ys.map Gate.row) (ys.map Gate.col) G₁)
      (sep d.S d.q d.cs) (ParityPivotDual.col ((B++(D++U))++ys.map Gate.col) h) p := by
  intro p hp
  have s := z.labels
  have lp := ParityPeel.split_before s
  have rp := ParityPeel.split_after s
  have reg := chart_free lp rp s.before (ParityPeel.outside s) full
  have away := z.data.outside p hp
  obtain ⟨x,y⟩ := z.data.old p hp
  have pr : p.row ∈ B++(D++U) := by simp [x]
  have pc : p.col ∈ N++(E++W) := by simp [y]
  have sec := (ParityRestore.copied s z.data o sch).active p hp
  apply retained prod s.after reg (fun _ h => List.mem_append.mpr (.inl h))
    (fun _ hj => right_board d z hj) (List.mem_append.mpr (.inl pr)) (by simp [x])
    (s.sep _ pc) (by simp [y]) z.post away sec
  refine ParityShieldCarry.copied (widen d z sch) ?_ pr pc (old p hp) upd.1
  intro t ht
  have u := sch.fromRow t ht
  have v := (o.1.row _ u).1
  have ⟨l,r⟩ := ParityPeelData.exchanged s
  exact ⟨(List.pairwise_append.mp z.data.order).2.2 p hp t ht,away.1 _ (l _ u).1 (l _ u).2,
    (on_path d z).2 v,away.2 _ (r _ v).1 (r _ v).2⟩

def interior (d : ParityTight.Dual G sup K P) (Z W : List V)
    (ys : List (Gate V)) (J : K) (i j : V) :=
  J ∈ d.cs ∧ 0 < d.q J ∧ d.S J i = d.S J j ∧
  (∀ k ∈ Z++W, d.S J k ≠ d.S J i) ∧
  (∀ p ∈ ys, d.S J p.row = d.S J p.col ∧ d.S J i ≠ d.S J p.row)

variable [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  (mat : ParityBR.Match G (fun i => i ∈ (L++U)++(Z++W)) m)
  (hi : i ∈ H++D) (hj : j ∈ N++(E++W)) (post : j ∈ N'++(E++ys.map Gate.col))
  (wherever : interior d Z W ys J i j)

include z o sch full prod mat hi hj post wherever in
theorem pivot
    (tight : d.h i + d.h j < sep d.S d.q d.cs i j + (d.q J + d.q J)) :
    current B' N' D E (ys.map Gate.row) (ys.map Gate.col) G₁ i j = M i j := by
  obtain ⟨g,up,good,bal,ev⟩ := initial d z mat o.1 sch
  have sz := (ParityNonzero.regular (basic z.labels) o).1
  have big : ((L++U)++ys.map Gate.col).length = ((Z++W)++ys.map Gate.row).length := by
    simp only [List.length_append,List.length_map] at sz ⊢; rw [sz]
  have ix : i ∈ B++(D++U) := by
    rcases List.mem_append.mp hi with l|r
    · exact List.mem_append.mpr (.inl (z.labels.old.mem_iff.mpr (List.mem_append.mpr (.inl l))))
    · simp [r]
  have iy : i ∈ B'++(D++ys.map Gate.row) := by
    rcases List.mem_append.mp hi with l|r
    · exact List.mem_append.mpr (.inl (z.labels.new.mem_iff.mpr (List.mem_append.mpr (.inl l))))
    · simp [r]
  have s := z.labels
  have a' := ParityPeel.split_before s
  have b' := ParityPeel.split_after s
  have oldM : build a m M ys i j = M i j :=
    ParityInstall.keep _ _ _ _ _ (fun _ hp => ParityRestore.new_label s ix hp)
      (fun p hp e => z.fresh p hp (e ▸ hj))
  rw [current,pad,if_pos ⟨iy,post⟩,←oldM]
  obtain ⟨mem,pos,side,avoid,far⟩ := wherever
  refine ParityShield.stable a' b' s.before s.after big (ParityPeel.outside s) full prod hi post
    (s.sep _ hj) (z.post _ post) ?_ d.nonneg bal ev mem pos side ?_ ?_
  · intro x hx y hy
    have bx : x ∈ (B++(D++U))++ys.map Gate.col := by
      rcases List.mem_cons.mp hx with e|e
      · exact List.mem_append.mpr (.inl (e.symm ▸ ix))
      · exact a'.mem_iff.mpr (List.mem_append.mpr (.inr e))
    have by' : y ∈ (N++(E++W))++ys.map Gate.row := by
      rcases List.mem_cons.mp hy with e|e
      · exact List.mem_append.mpr (.inl (e.symm ▸ hj))
      · exact List.mem_append.mpr ((List.mem_append.mp e).imp (fun w => (on_path d z).2 w) id)
    exact good _ bx _ by'
  · intro t ht
    rcases List.mem_append.mp ht with e|e
    · exact avoid t e
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp e
      exact Ne.symm (far p hp).2
  · rw [up.1 i (List.mem_append.mpr (.inl ix)),up.1 j (List.mem_append.mpr (.inr hj))]
    exact tight

include z o sch full prod upd old mat hi hj post wherever in
theorem restored (ok : Feas (current B' N' D E (ys.map Gate.row) (ys.map Gate.col) G₁)
    (sep d.S d.q d.cs) (ParityPivotDual.col ((B++(D++U))++ys.map Gate.col) h))
    (l : legal (current B' N' D E (ys.map Gate.row) (ys.map Gate.col) G₁) (program xs ys))
    (tight : sep d.S d.q d.cs i j = d.h i + d.h j) :
    run (current B' N' D E (ys.map Gate.row) (ys.map Gate.col) G₁) (program xs ys) i j =
      M i j := by
  have ix : i ∈ B++(D++U) := by
    rcases List.mem_append.mp hi with l|r
    · exact List.mem_append.mpr (.inl (z.labels.old.mem_iff.mpr (List.mem_append.mpr (.inl l))))
    · simp [r]
  have pos := wherever.2.1
  have prev := pivot d z o sch full prod mat hi hj post wherever (by grind)
  refine Eq.trans (program_stable d.nonneg z.shape upd.2.2 ok l z.data.order
    (quiet d z o sch full prod upd old) wherever.1 pos wherever.2.2.1 wherever.2.2.2.2 ?_) prev
  unfold ParityPivotDual.col
  rw [if_pos (List.mem_append.mpr (.inl ix)),if_neg (z.labels.sep _ hj),
    upd.1 _ (List.mem_append.mpr (.inl ix)),upd.1 _ (List.mem_append.mpr (.inr hj))]
  grind

def Protected (d : ParityTight.Dual G sup K P) (M out : V → V → F)
    (N N' D E W H Z : List V) (ys : List (Gate V)) :=
  ∀ J i j, i ∈ H++D → j ∈ N++(E++W) → j ∈ N'++(E++ys.map Gate.col) →
    interior d Z W ys J i j → sep d.S d.q d.cs i j = d.h i + d.h j → out i j = M i j

include z old in
theorem actual (outcome : Output d A rs M B N B' N' D E U W L Z xs ys) :
    Basis A rs B' ∧ ∃ m G₂ h out,
      let a := tags (L++U) m ys
      let T := ys.map Gate.row
      let C := ys.map Gate.col
      let u := ParityPivotDual.col ((B++(D++U))++C) h
      ParityBR.Match G (fun i => i ∈ (L++U)++(Z++W)) m ∧
      Updated d B N D E U W xs ys a m h ∧
      (∀ S, Product ((B++(D++U))++C) ((B'++(D++T))++W) S (build a m M ys) G₂) ∧
      out = run (current B' N' D E T C G₂) (program xs ys) ∧
      Feas out (sep d.S d.q d.cs) u ∧ (∀ p ∈ xs++ys, Full out p) ∧
      (∃ K₂, Represents A rs B' N' (D++T) (E++C) out K₂) ∧
      Protected d M out N N' D E W H Z ys := by
  obtain ⟨basis,n,mm,oo,sc,ff,F₂,g,up,pd,_,_,ok,legal,fin,done,repr⟩ := outcome
  refine ⟨basis,n,F₂,g,_,mm,up,pd,rfl,fin,done,repr,?_⟩
  intro k i j ih jn jn' cut tight
  exact restored d z oo sc ff (pd _) up old mm ih jn jn' cut ok legal tight

#print axioms widen
#print axioms quiet
#print axioms pivot
#print axioms restored
#print axioms actual
end ParityShieldRound
