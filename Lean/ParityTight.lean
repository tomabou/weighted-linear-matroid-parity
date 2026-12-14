import ParityBR

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
A tight perfect matching forces every perfect matching on the same
vertex set to be tight (Iwata–Kobayashi, Lemma 5.2). The signed
endpoint prices and nonnegative separation charges are in an ordered
additive group. No laminarity, bipartition or scalar field is needed.
-/
namespace ParityTight
open ParityBR ParityBud Lean.Grind
variable {V K P : Type}
  {G : Graph V} {E : V → V → Prop} {xs : List V} {m n : V → V}
  {es fs : List (V × V)}

def plain (E : V → V → Prop) : Graph V := ⟨E,fun _ => False⟩

structure Dual (G : Graph V) (E : V → V → Prop) (K P : Type)
    [IntModule P] [LE P] [LT P] where
  h : V → P
  S : K → V → Bool
  q : K → P
  cs : List K
  nonneg : ∀ k ∈ cs, 0 ≤ q k
  feasible : ∀ x y, E x y → sep S q cs x y ≤ h x + h y
  edge : ∀ x y, G.edge x y ↔ E x y ∧ sep S q cs x y = h x + h y
  pos : ∀ c, G.pos c ↔ ∃ k ∈ cs, 0 < q k ∧ c = (fun i => S k i = true)

def Agrees (m : V → V) (es : List (V × V)) :=
  ∀ e ∈ es, m e.1 = e.2 ∧ m e.2 = e.1

/-- List each pair once, in either orientation. -/
theorem enumerate [DecidableEq V] (nd : xs.Nodup) (M : Match G (fun i => i ∈ xs) m) :
    ∃ es, (ends es).Perm xs ∧ Agrees m es := by
  generalize h : xs.length = a
  induction a using Nat.strongRecOn generalizing xs with
  | ind a ih =>
    subst a
    cases xs with
    | nil => exact ⟨[],.refl _,by simp [Agrees]⟩
    | cons i is =>
      have eq := M.inv i List.mem_cons_self
      have hj := (List.mem_cons.mp (M.maps i List.mem_cons_self)).resolve_left
        (Ne.symm (M.non i List.mem_cons_self))
      obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
      have len := List.length_erase_of_mem hj
      have pos := List.length_pos_of_mem hj
      have small : (is.erase (m i)).length < (i::is).length := by
        rw [List.length_cons]; omega
      have sub : ∀ z ∈ is.erase (m i), z ∈ i::is :=
        fun z hz => List.mem_cons_of_mem _ (tail.mem_erase_iff.mp hz).2
      have closed : ∀ z ∈ is.erase (m i), m z ∈ is.erase (m i) := by
        intro z hz
        have h₁ := (tail.mem_erase_iff.mp hz).1
        have zm := sub z hz
        have ie := M.inv z zm
        have e : m z ≠ i := fun e => h₁ (ie.symm.trans (congrArg m e))
        refine tail.mem_erase_iff.mpr ⟨?_,(List.mem_cons.mp (M.maps z zm)).resolve_left e⟩
        intro he
        have zi := ie.symm.trans ((congrArg m he).trans eq)
        exact absent (zi ▸ (tail.mem_erase_iff.mp hz).2)
      obtain ⟨es,hp,ha⟩ := ih _ small (tail.erase _) (ParityBR.restrict M sub closed) rfl
      refine ⟨(i,m i)::es, ?_, ?_⟩
      · exact ((hp.cons (m i)).trans (List.perm_cons_erase hj).symm).cons i
      · intro e he
        rcases List.mem_cons.mp he with rfl|he
        · exact ⟨rfl,eq⟩
        · exact ha e he

theorem ends_iff {x : V} : x ∈ ends es ↔ ∃ e ∈ es, x = e.1 ∨ x = e.2 := by
  induction es with
  | nil => simp [ends]
  | cons e es ih =>
    rcases e with ⟨i,j⟩
    simp only [ends,List.mem_cons,ih]
    constructor
    · rintro (rfl | rfl | ⟨e,h,f⟩)
      · exact ⟨_,.inl rfl,.inl rfl⟩
      · exact ⟨_,.inl rfl,.inr rfl⟩
      · exact ⟨_,.inr h,f⟩
    · rintro ⟨e,(rfl|he),eq⟩
      · exact eq.elim Or.inl (fun h => .inr (.inl h))
      · exact .inr (.inr ⟨e,he,eq⟩)

theorem zero (s : V → Bool) : pop s xs = 0 ↔ ∀ x ∈ xs, s x ≠ true := by
  induction xs with
  | nil => simp [pop]
  | cons x xs ih =>
    cases h : s x <;> simp [pop,h,ih]

theorem few (s : V → Bool) (nd : xs.Nodup) :
    pop s xs ≤ 1 ↔ Few (fun x => x ∈ xs ∧ s x = true) := by
  induction xs with
  | nil => simp [pop,Few]
  | cons x xs ih =>
    obtain ⟨no,nt⟩ := List.nodup_cons.mp nd
    cases h : s x with
    | false =>
      rw [pop,h,Bool.toNat_false,Nat.zero_add,ih nt]
      unfold Few
      simp only [List.mem_cons]
      grind
    | true =>
      rw [pop,h,Bool.toNat_true]
      constructor
      · intro bound
        have all := (zero s).mp (show pop s xs = 0 by omega)
        intro i j hi hj
        simp only [List.mem_cons] at hi hj
        grind
      · intro f
        have z : pop s xs = 0 := by
          apply (zero s).mpr
          intro y hy he
          have yx := f y x ⟨List.mem_cons_of_mem _ hy,he⟩ ⟨List.mem_cons_self,h⟩
          exact no (yx ▸ hy)
        omega

def out (s : V → Bool) (m : V → V) (x : V) := s x && !(s (m x))

theorem count (s : V → Bool) (ag : Agrees m es) :
    crosses s es = pop (out s m) (ends es) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨x,y⟩
    have eq := ag (x,y) List.mem_cons_self
    have a : m x = y := eq.1
    have b : m y = x := eq.2
    rw [crosses,ends,pop,pop,ih (fun z hz => ag z (List.mem_cons_of_mem _ hz))]
    cases sx : s x <;> cases sy : s y <;> simp [out,a,b,sx,sy]

theorem crossing_few (s : V → Bool) (nd : xs.Nodup) (hp : (ends es).Perm xs)
    (ag : Agrees m es) :
    crosses s es ≤ 1 ↔ Few (fun i => i ∈ xs ∧ s i = true ∧ ¬s (m i) = true) := by
  rw [count s ag,pop_perm _ hp,few _ nd]
  simp [Few,out]

variable [IntModule P] {Q : V → V → P} {h : V → P}
  {S : K → V → Bool} {q : K → P} {cs : List K}

theorem sep_symm (S : K → V → Bool) (q : K → P) (cs : List K) (x y : V) :
    sep S q cs x y = sep S q cs y x := by
  induction cs with
  | nil => rfl
  | cons k cs ih =>
    rw [sep,sep,ih]; split <;> split <;> grind

theorem eq_edges (h : V → P) (Q : V → V → P)
    (e : ∀ e ∈ es, Q e.1 e.2 = h e.1 + h e.2) :
    cost Q es = price h (ends es) := by
  induction es with
  | nil => rfl
  | cons p es ih =>
    cases p with | mk x y =>
      have eq : Q x y = h x + h y := e _ List.mem_cons_self
      rw [cost,eq,ih (fun t ht => e _ (List.mem_cons_of_mem _ ht))]
      simp only [price,ends,List.map_cons,List.sum_cons]; grind

theorem copies_zero (a : Nat) : copies (0:P) a = 0 := by
  induction a with
  | zero => rfl
  | succ a ih => rw [copies,ih]; grind

variable [LE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem binding (e : ∀ e ∈ es, Q e.1 e.2 ≤ h e.1 + h e.2)
    (eq : cost Q es = price h (ends es)) :
    ∀ e ∈ es, Q e.1 e.2 = h e.1 + h e.2 := by
  induction es with
  | nil => simp
  | cons p es ih =>
    cases p with | mk x y =>
      have l : Q x y ≤ h x + h y := e _ List.mem_cons_self
      have rest : ∀ e ∈ es, Q e.1 e.2 ≤ h e.1 + h e.2 :=
        fun t ht => e _ (List.mem_cons_of_mem _ ht)
      have r := cost_dual rest
      have whole : Q x y + cost Q es = (h x + h y) + price h (ends es) := by
        simp only [cost,ends,price,List.map_cons,List.sum_cons] at eq ⊢; grind
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · change Q x y = h x + h y; grind
      · exact ih rest (by grind) _ hz

theorem compare_one {w : P} (nonneg : 0 ≤ w) {a b : Nat}
    (par : a % 2 = b % 2) (lo : 0 < w → a ≤ 1) :
    copies w a ≤ copies w b ∧ (copies w a = copies w b → 0 < w → b ≤ 1) := by
  by_cases hw : 0 < w
  · have small := lo hw
    by_cases hb : b ≤ 1
    · have ab : a = b := by omega
      subst b; grind
    · have big := copies_two nonneg (n:=b) (by omega)
      have e : copies w a ≤ w := by
        rcases (show a = 0 ∨ a = 1 by omega) with h|h <;> rw [h] <;>
          simp only [copies] <;> grind
      grind
  · have he : w = 0 := by grind
    rw [he,copies_zero,copies_zero]
    grind

theorem compare_cost (hp : (ends es).Perm (ends fs))
    (nn : ∀ k ∈ cs, 0 ≤ q k)
    (lo : ∀ k ∈ cs, 0 < q k → crosses (S k) es ≤ 1) :
    cost (sep S q cs) es ≤ cost (sep S q cs) fs ∧
      (cost (sep S q cs) es = cost (sep S q cs) fs →
        ∀ k ∈ cs, 0 < q k → crosses (S k) fs ≤ 1) := by
  induction cs with
  | nil => simp only [cost_nil]; constructor <;> first | grind | simp
  | cons k cs ih =>
    obtain ⟨tail,rest⟩ := ih (fun i hi => nn _ (List.mem_cons_of_mem _ hi))
      (fun i hi => lo _ (List.mem_cons_of_mem _ hi))
    obtain ⟨head,eq⟩ := compare_one (a:=crosses (S k) es) (b:=crosses (S k) fs)
      (nn k List.mem_cons_self)
      (by rw [crossing_parity,crossing_parity,pop_perm _ hp])
      (lo k List.mem_cons_self)
    rw [cost_cons,cost_cons _ _ _ _ fs]
    refine ⟨OrderedAdd.add_le_add head tail,?_⟩
    intro he i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact eq (by grind)
    · exact rest (by grind) _ hi

variable (d : Dual G E K P)

omit [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
include d in
theorem forget (M : Match G (fun i => i ∈ xs) m) :
    Match (plain E) (fun i => i ∈ xs) m where
  maps := M.maps
  inv := M.inv
  non := M.non
  edge := fun x hx => ((d.edge _ _).mp (M.edge x hx)).1
  tight := fun _ hc => False.elim hc

include d in
theorem tight_cost (nd : xs.Nodup) (M : Match G (fun i => i ∈ xs) m)
    (N : Match (plain E) (fun i => i ∈ xs) n)
    (ep : (ends es).Perm xs) (ma : Agrees m es)
    (fp : (ends fs).Perm xs) (na : Agrees n fs) :
    (∀ e ∈ fs, sep d.S d.q d.cs e.1 e.2 = d.h e.1 + d.h e.2) ∧
      ∀ k ∈ d.cs, 0 < d.q k → crosses (d.S k) fs ≤ 1 := by
  have low : ∀ k ∈ d.cs, 0 < d.q k → crosses (d.S k) es ≤ 1 := by
    intro k hk hq
    apply (crossing_few _ nd ep ma).mpr
    exact M.tight _ ((d.pos _).mpr ⟨k,hk,hq,rfl⟩)
  have cert : cost (sep d.S d.q d.cs) es = price d.h (ends es) := by
    apply eq_edges
    intro e he
    have hx : e.1 ∈ xs := ep.mem_iff.mp (ends_iff.mpr ⟨e,he,.inl rfl⟩)
    have h := ((d.edge _ _).mp (M.edge e.1 hx)).2
    rw [(ma e he).1] at h
    exact h
  have feas : ∀ e ∈ fs, sep d.S d.q d.cs e.1 e.2 ≤ d.h e.1 + d.h e.2 := by
    intro e he
    have hx : e.1 ∈ xs := fp.mem_iff.mp (ends_iff.mpr ⟨e,he,.inl rfl⟩)
    have h : E e.1 (n e.1) := N.edge e.1 hx
    rw [(na e he).1] at h
    exact d.feasible _ _ h
  have perm := ep.trans fp.symm
  rw [price_perm _ perm] at cert
  obtain ⟨le,equal⟩ := compare_cost perm d.nonneg low
  have := cost_dual feas
  exact ⟨binding feas (by grind),equal (by grind)⟩

/- IK Lemma 5.2, stated in terms of the mate maps. -/
include d in
theorem promote [DecidableEq V] (nd : xs.Nodup) (M : Match G (fun i => i ∈ xs) m)
    (N : Match (plain E) (fun i => i ∈ xs) n) : Match G (fun i => i ∈ xs) n := by
  obtain ⟨es,ep,ma⟩ := enumerate nd M
  obtain ⟨fs,fp,na⟩ := enumerate nd N
  obtain ⟨edges,cap⟩ := tight_cost d nd M N ep ma fp na
  refine ⟨N.maps,N.inv,N.non,?_,?_⟩
  · intro x hx
    refine (d.edge x _).mpr ⟨N.edge x hx,?_⟩
    obtain ⟨e,he,heq⟩ := ends_iff.mp (fp.mem_iff.mpr hx)
    have h := edges e he
    rcases heq with rfl|rfl
    · rw [(na e he).1,h]
    · rw [(na e he).2,sep_symm,h]; grind
  · intro c hc
    obtain ⟨k,hk,hq,rfl⟩ := (d.pos c).mp hc
    exact (crossing_few _ nd fp na).mp (cap k hk hq)

include d in
theorem unique [DecidableEq V] (nd : xs.Nodup) (uniq : Unique G (fun i => i ∈ xs)) :
    Unique (plain E) (fun i => i ∈ xs) := by
  obtain ⟨m,M,single⟩ := uniq
  exact ⟨m,forget d M,fun n N => single n (promote d nd M N)⟩

#print axioms enumerate
#print axioms ends_iff
#print axioms zero
#print axioms few
#print axioms count
#print axioms crossing_few
#print axioms sep_symm
#print axioms eq_edges
#print axioms copies_zero
#print axioms binding
#print axioms compare_one
#print axioms compare_cost
#print axioms forget
#print axioms tight_cost
#print axioms promote
#print axioms unique
end ParityTight
