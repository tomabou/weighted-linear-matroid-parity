import ParityCollision
import ParityInit

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
/-!
Start the actual greedy elimination on the input and finish from a
source-free table without assuming it is already in paired order.
-/
namespace ParityDecode
open Lean.Grind ParityCode ParityLayout ParityBridge ParityBud ParityTerminal
  ParityDefect ParityPad ParityUnperturb ParityCollision

def picked (B : List Nat) (e : Nat × Nat) := decide (e.1 ∈ B)

variable {G : Pairs Nat} {B N : List Nat}
theorem partners (h : defect B G = 0) (e : Nat × Nat) (he : e ∈ G) :
    e.1 ∈ B ↔ e.2 ∈ B := by
  have hs := List.filter_eq_nil_iff.mp (List.length_eq_zero_iff.mp h) e he
  by_cases a : e.1 ∈ B <;> by_cases b : e.2 ∈ B <;> simp_all [single]

theorem filter_ends (f : Nat → Bool)
    (same : ∀ e ∈ G, f e.1 = f e.2) :
    (ends G).filter f = ends (G.filter fun e => f e.1) := by
  induction G with
  | nil => rfl
  | cons a tail ih =>
    obtain ⟨x,y⟩ := a
    have eq : f x = f y := same _ List.mem_cons_self
    have it := ih (fun e he => same e (List.mem_cons_of_mem _ he))
    cases h : f y <;> simp [ends,eq,h,it]

theorem reorder (part : (ends G).Perm (B++N)) (nodup : (ends G).Nodup)
    (h : defect B G = 0) :
    B.Perm (ends (G.filter (picked B))) ∧
    N.Perm (ends (G.filter (fun e => !(picked B e)))) := by
  have off : ∀ y ∈ N, y ∉ B := fun y hy hx =>
    (List.nodup_append.mp (part.nodup_iff.mp nodup)).2.2 y hx y hy rfl
  let f := fun x => decide (x ∈ B)
  have sm : ∀ e ∈ G, f e.1 = f e.2 := fun e he => by simp [f,partners h e he]
  have a := part.filter f
  have b := part.filter (fun x => !f x)
  rw [filter_ends _ sm,List.filter_append,List.filter_eq_self.mpr
    (show ∀ x ∈ B, f x = true from fun _ hx => decide_eq_true hx),
    List.filter_eq_nil_iff.mpr (show ∀ x ∈ N, ¬ f x = true from
      fun x hx => by simp [f,off x hx]),List.append_nil] at a
  rw [filter_ends _ (fun e he => congrArg (!·) (sm e he)),List.filter_append,
    List.filter_eq_nil_iff.mpr (show ∀ x ∈ B, ¬ (!f x) = true from fun _ hx => by simp [f,hx]),
    List.filter_eq_self.mpr (show ∀ x ∈ N, (!f x) = true from
      fun x hx => by simp [f,off x hx]),List.nil_append] at b
  exact ⟨a.symm,b.symm⟩

variable {F P Q : Type} [Field F]
theorem arrange {A M L : Nat → Nat → F} {rs D E B' N' : List Nat}
    (rep : Represents A rs B N D E M L) (rows : B.Perm B') (cols : N.Perm N') :
    Represents A rs B' N' D E M L := by
  refine ⟨rep.pivot, fun _ hi _ hj => rep.solve _ hi _ (cols.mem_iff.mpr hj),?_⟩
  intro i hi y hy
  rw [← rep.real i hi y (cols.mem_iff.mpr hy)]
  exact lin_perm _ rows.symm

variable [IntModule Q] [LE Q]

theorem close {A M L : Nat → Nat → F} {rs cs : List Nat} {t : Nat → Nat × Nat}
    {S : Nat → Nat → Bool} {a q : Nat → Q} {v : Nat × Nat → Q}
    (part : (ends G).Perm (B++N)) (nd : (ends G ++ ends (cs.map t)).Nodup)
    (base : Basis A rs B) (rep : Represents A rs B N (dr (cs.map t)) (dc (cs.map t)) M L)
    (h : defect B G = 0) (uniq : cs.Nodup)
    (whole : ∀ j ∈ cs, ∀ e ∈ G, S j e.1 = S j e.2)
    (diff : ∀ j ∈ cs, ∀ k ∈ cs, S j (t k).1 ≠ S j (t k).2 ↔ j = k)
    (nonneg : ∀ j ∈ cs, 0 ≤ q j)
    (df1 : ∀ e ∈ G, ParityPivotDual.col B a e.1 + ParityPivotDual.col B a e.2 = v e)
    (df2 : ∀ i j, M i j ≠ 0 → sep S q cs i j ≤ a i + a j)
    (df3 : ∀ j ∈ cs, a (t j).1 + a (t j).2 = q j) :
    Nonempty (Cert A rs G v (G.filter (picked B)) Nat) := by
  have hp := filter_split G (picked B)
  obtain ⟨pr,pc⟩ := reorder part (List.nodup_append.mp nd).1 h
  have en := ends_perm hp
  rw [ends_append] at en
  refine ⟨⟨_,cs,t,M,L,hp,(en.append_right _).nodup_iff.mp nd,
    basis_perm A rs base pr, arrange rep pr pc,a,q,S,uniq,?_,diff,nonneg,?_,?_,df2,df3⟩⟩
  · exact fun j hj e he => whole j hj e (hp.mem_iff.mpr he)
  · intro e he
    obtain ⟨he,hb⟩ := List.mem_filter.mp he
    have l : e.1 ∈ B := of_decide_eq_true hb
    have eq := df1 e he
    rw [ParityPivotDual.col,ParityPivotDual.col,if_pos l,if_pos ((partners h e he).mp l)] at eq
    grind
  · intro e he
    obtain ⟨he,hb⟩ := List.mem_filter.mp he
    have l : e.1 ∉ B := by simpa [picked] using hb
    have eq := df1 e he
    rwa [ParityPivotDual.col,ParityPivotDual.col,if_neg l,if_neg (mt (partners h e he).mpr l)] at eq

variable (u : Input F P) {q : ParityInit.Table Nat F}
def cost (v : Nat × Nat → Q) (half : Q → Q) (j : Nat) := half (v (pair (j/2)))

omit [Field F] [LE Q] in
theorem share (v : Nat × Nat → Q) (half : Q → Q) (eq : ∀ a, half a + half a = a)
    (e : Nat × Nat) (he : e ∈ lines u) : cost v half e.1 + cost v half e.2 = v e := by
  have h : ∃ i, e = pair i := by
    rcases List.mem_append.mp he with h|h <;> obtain ⟨i,_,rfl⟩ := List.mem_map.mp h <;> exact ⟨i,rfl⟩
  obtain ⟨i,rfl⟩ := h
  simp only [cost,pair,show 2*i/2=i by omega,show (2*i+1)/2=i by omega,eq]

def signed (B : List Nat) (c : Nat → Q) (i : Nat) :=
    if i ∈ B then -c i else c i

variable [LT Q] [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q]

theorem first (v : Nat × Nat → Q) (half : Q → Q) (eq : ∀ a, half a + half a = a)
    (valid : ParityInit.Valid (matrix u) u.rows (ends (lines u)) (cost v half) q)
    (zero : defect q.B (lines u) = 0) :
    Nonempty (Cert (matrix u) u.rows (lines u) v ((lines u).filter (picked q.B)) Nat) := by
  let c := cost v half
  refine close (cs:=[]) (t:=fun _ => (0,0)) (S:=fun _ _ => false)
    (a:=signed q.B c) (q:=fun _ => 0) valid.part (by simpa [ends,lines] using nd u)
    valid.basis valid.rep zero (by simp) (by simp) (by simp) (by simp) ?_ ?_ (by simp)
  · intro e he
    have h (j) : ParityPivotDual.col q.B (signed q.B c) j = c j := by
      unfold ParityPivotDual.col signed
      split <;> grind
    rw [h,h]; exact share u v half eq _ he
  · intro i j nz
    obtain ⟨hi,hj⟩ := valid.panel i j nz
    have off : j ∉ q.B := fun h =>
      (List.nodup_append.mp (valid.part.nodup_iff.mp (nd u))).2.2 _ h _ hj rfl
    have lo : c i ≤ c j := valid.df2 i j nz
    rw [sep,signed,signed,if_pos hi,if_neg off]
    grind

variable [DecidableEq F] [DecidableLE Q] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

/-- The initialized branch either needs a real search or already solves the
original instance. All matrices and partitions are obtained from the input. -/
theorem start (sc : Scalars P) (π : Forget Q P)
    (v : Nat × Nat → Q) (half : Q → Q) (eq : ∀ a, half a + half a = a)
    (e : ∀ i ∈ lines u, π.map (v i) = ParityPenalty.extend (extra u) u.w (penalty u sc) i)
    (even : u.m % 2 = 0) :
    ∃ t, ParityInit.greedy (matrix u) u.rows (ends (lines u)) (cost v half) = some t ∧
      ParityInit.Valid (matrix u) u.rows (ends (lines u)) (cost v half) t ∧
      (0 < defect t.B (lines u) ∨
        (defect t.B (lines u) = 0 ∧
         u.right (answer u sc ((lines u).filter (picked t.B))))) := by
  have sub : ends (extra u) ⊆ ends (lines u) := by
    rw [lines,ends_append]; exact List.subset_append_right _ _
  obtain ⟨t,run,h⟩ := ParityInit.start (A:=matrix u) (rs:=u.rows)
    List.nodup_range (nd u) sub (padded u even) (cost v half)
  refine ⟨t,run,h,?_⟩
  by_cases zero : defect t.B (lines u) = 0
  · obtain ⟨z⟩ := first u v half eq h zero
    exact .inr ⟨zero,(terminal π u sc z e).2⟩
  · exact .inl (Nat.pos_of_ne_zero zero)

#print axioms partners
#print axioms filter_ends
#print axioms reorder
#print axioms arrange
#print axioms close
#print axioms share
#print axioms first
#print axioms start
end ParityDecode
