import ParityPriceRead

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
The initial source self-edges are wrapped by singleton source cuts. The
other split pairs move directly. The moving cuts and
the dual update are computed from the greedy panel.
-/
namespace ParityPriceMotion
open Lean.Grind ParityCode ParityPrice ParityPriceDigits ParityPad ParityCollision
  ParityDefect ParityGuard ParityDecode ParityBud ParityProgressNext
  ParityProgressSlope ParityShieldPort ParityProgressWitness

variable {P F Q : Type} (u : Input F P) (B : List Nat)

def S (k v : Nat) : Bool := decide (v/2 = k)

theorem real {e : Nat × Nat} (he : e ∈ lines u) : e.1/2 = e.2/2 := by
  obtain ⟨i,_,rfl⟩ := paired u e he
  simp only [pair]
  omega

theorem circ {e : Nat × Nat} (he : e ∈ lines u) :
    pair (e.1/2) = e ∧ e.1/2 < count u := by
  obtain ⟨i,hi,rfl⟩ := paired u e he
  simp only [pair]
  exact ⟨by congr 1 <;> omega,by omega⟩

theorem roles {e : Nat × Nat} (he : e ∈ lines u) (x : Nat) (hx : x=e.1 ∨ x=e.2) :
    role u B x = if single B e then .plus else .idle := by
  obtain ⟨h,h'⟩ := circ u he
  have eq : x/2=e.1/2 := hx.elim (fun t => t ▸ rfl) (fun t => t.symm ▸ (real u he).symm)
  simp [role,eq,h',h]

theorem sparse (k : Nat) :
    ((lines u).filter (fun e => single B e && S k e.1)).length ≤ 1 := by
  apply ParityDefect.subset_bound (B:=[pair k])
    ((ParitySenderReal.nd_lines (nd u)).sublist List.filter_sublist)
  intro e he
  obtain ⟨h,m⟩ := List.mem_filter.mp he
  have eq := _root_.of_decide_eq_true (Bool.and_eq_true_iff.mp m).2
  rw [List.mem_singleton,←eq]
  exact (circ u h).1.symm

theorem separate (cs : List Nat) (hn : cs.Nodup) (x : Nat) :
    (cs.filter (fun k => S k x)).length ≤ 1 := by
  apply ParityDefect.subset_bound (B:=[x/2]) (hn.sublist List.filter_sublist)
  intro k h
  exact List.mem_singleton.mpr (_root_.of_decide_eq_true (List.mem_filter.mp h).2).symm

theorem missing (cs : List Nat) (x : Nat) :
    (cs.filter (fun k => S k x)).isEmpty = true ↔ x/2 ∉ cs := by
  rw [List.isEmpty_iff,List.filter_eq_nil_iff]
  simp only [S,decide_eq_true_eq]
  exact ⟨fun h m => h _ m rfl,fun h k m e => h (e.symm ▸ m)⟩

variable [IntModule Q]

theorem depth_eq (cs : List Nat) (hn : cs.Nodup) (δ : Q) (x : Nat) :
    depth S (fun _ => δ) cs x = if x/2 ∈ cs then δ else 0 := by
  induction cs with
  | nil => simp [depth]
  | cons k ks ih =>
    obtain ⟨absent,nd'⟩ := List.nodup_cons.mp hn
    simp only [depth,ih nd',List.mem_cons,S]
    simp only [decide_eq_true_eq]
    split <;> split <;> split <;> grind

theorem internal_sep (cs : List Nat) (q : Nat → Q) (i j : Nat) (h : i/2=j/2) :
    sep S q cs i j = 0 := by
  induction cs with
  | nil => rfl
  | cons k ks ih => rw [sep,ih]; simp [S,h]; grind

theorem zero_sep (cs : List Nat) (i j : Nat) : sep S (fun _ => (0:Q)) cs i j = 0 := by
  induction cs with
  | nil => rfl
  | cons k ks ih => rw [sep,ih]; split <;> grind

def vert (cs : List Nat) (a : Nat → Q) (δ : Q) (x : Nat) :=
  if role u B x = .plus ∧ x/2 ∉ cs then a x - δ else a x

theorem motion (cs : List Nat) (hn : cs.Nodup) (a : Nat → Q) (δ : Q) :
    Motion (lines u) B S [] cs [] pair a (vert u B cs a δ) (fun _ => 0) (fun _ => δ) δ where
  real := by intro k _ e he; rw [S,S,real u he]
  unique := .nil
  dummy := by simp
  outside := by simp
  normal := by simp
  sparse := by intro k _; exact sparse u B k
  separate := by intro e _ _; exact separate cs hn _
  df3 := by simp
  df3' := by simp
  held := by simp
  raise := by intros; grind
  pair := by
    intro e he h
    simp [vert,roles u B he _ (.inl rfl),roles u B he _ (.inr rfl),h]
  source := by
    intro e he h v hv
    have eq : v/2=e.1/2 := hv.elim (fun t => t ▸ rfl) (fun t => t.symm ▸ (real u he).symm)
    simp only [vert,roles u B he _ hv,h,missing,eq,↓reduceIte,true_and]

theorem speed (cs : List Nat) (hn : cs.Nodup) (active : ∀ k ∈ cs,
      k < count u ∧ single B (pair k) = true)
    (a : Nat → Q) (δ : Q) (v : Nat) :
    height S ([]++cs++[]) (vert u B cs a δ) (fun _ => δ) v = move (role u B v) (a v) δ := by
  simp only [height,List.nil_append,List.append_nil,depth_eq cs hn,vert]
  by_cases h : v/2 ∈ cs
  · rw [if_pos h,(ParityPriceDigits.active u).mpr (active _ h)]
    simp [h,move]
  · rw [if_neg h]
    unfold role
    split <;> simp [move,h] <;> grind

variable [Field F] [DecidableEq F] (t : ParityInit.Table Nat F)

def wrapped (k : Nat) :=
  single t.B (pair k) && decide (t.M (2*k) (2*k+1) ≠ 0 ∨ t.M (2*k+1) (2*k) ≠ 0)

def cuts := (List.range (count u)).filter (wrapped t)

theorem nodup : (cuts u t).Nodup := List.nodup_range.sublist List.filter_sublist

theorem enabled (k : Nat) (hk : k ∈ cuts u t) :
    k < count u ∧ single t.B (pair k) = true :=
  ⟨List.mem_range.mp (List.mem_filter.mp hk).1,(Bool.and_eq_true_iff.mp (List.mem_filter.mp hk).2).1⟩

theorem self (i j : Nat) (nz : t.M i j ≠ 0) (neq : i ≠ j) (same : i/2 = j/2)
    (plus : role u t.B i = .plus) : i/2 ∈ cuts u t := by
  obtain ⟨hi,s⟩ := (ParityPriceDigits.active u).mp plus
  refine List.mem_filter.mpr ⟨List.mem_range.mpr hi,Bool.and_eq_true_iff.mpr
    ⟨s,_root_.decide_eq_true ?_⟩⟩
  rcases (show (2*(i/2)=i ∧ 2*(i/2)+1=j) ∨ (2*(i/2)=j ∧ 2*(i/2)+1=i) by omega)
    with ⟨a,b⟩|⟨a,b⟩
  · exact .inl (by rw [b,a]; exact nz)
  · exact .inr (by rw [b,a]; exact nz)

theorem still (a : Nat → Q) (δ : Q) (i j : Nat) (nz : t.M i j ≠ 0)
    (neq : i ≠ j) (same : i/2 = j/2) :
    vert u t.B (cuts u t) a δ i = a i ∧ vert u t.B (cuts u t) a δ j = a j := by
  have p : role u t.B j = role u t.B i := by simp [role,same]
  unfold vert
  rw [p,←same]
  have h := self u t i j nz neq same
  rw [if_neg (by grind),if_neg (by grind)]
  exact ⟨rfl,rfl⟩

#print axioms real
#print axioms circ
#print axioms roles
#print axioms sparse
#print axioms separate
#print axioms missing
#print axioms depth_eq
#print axioms internal_sep
#print axioms zero_sep
#print axioms motion
#print axioms speed
#print axioms nodup
#print axioms enabled
#print axioms self
#print axioms still
end ParityPriceMotion
