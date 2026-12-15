import ParityInvoiceCore

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
A strict-prefix scheduler. The debit stream and the true hit set need
not share a single time. In particular, the open probe must include the
gap between the last paid event and an overspending tie. All prices can
be in an arbitrary decidable linear order. 'none' denotes infinity.
-/
namespace ParityLocalCut
open ParityInvoiceCore
variable {P : Type} [LE P]

def Best (H : P → Prop) (m : Option P) : Prop :=
  (∀ x, m = some x → H x) ∧ ∀ y, H y → ∃ x, m = some x ∧ x ≤ y

variable [Std.IsLinearOrder P] [DecidableLE P]

def earliest : List P → Option P
  | [] => none
  | x::xs => match earliest xs with
    | none => some x
    | some y => if x ≤ y then some x else some y

theorem earliest_best (xs : List P) : Best (· ∈ xs) (earliest xs) := by
  induction xs with
  | nil => simp [Best,earliest]
  | cons x xs ih =>
    rcases ih with ⟨h,l⟩
    rw [earliest]
    cases he : earliest xs with
    | none =>
      refine ⟨by simp, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with e | e
      · exact ⟨x,by first | rfl | grind,by grind⟩
      · obtain ⟨z,hz,_⟩ := l y e
        grind
    | some z =>
      have hz := h z he
      have lo : ∀ y ∈ xs, z ≤ y := by
        intro y hy
        obtain ⟨w,hw,hw'⟩ := l y hy
        grind
      dsimp only
      split <;> simp [Best] <;> grind

omit [DecidableLE P] in
theorem best_unique {H : P → Prop} {m n : Option P} (a : Best H m) (b : Best H n) : m = n := by
  cases m with
  | none =>
    cases n with
    | none => rfl
    | some y =>
      obtain ⟨_,e,_⟩ := a.2 y (b.1 y rfl)
      contradiction
  | some x =>
    obtain ⟨y,e,l⟩ := b.2 x (a.1 x rfl)
    obtain ⟨_,e',l'⟩ := a.2 y (b.1 y e)
    grind

def inside : Option P → P → Bool
  | none, _ => true
  | some s, t => !(decide (s ≤ t))

def upto : Option P → P → Bool
  | none, _ => true
  | some s, t => decide (t ≤ s)

abbrev Debits (P : Type) := List (P × Nat)

def sumAt (xs : Debits P) (p : P → Bool) :=
  (xs.map (fun a => if p a.1 then a.2 else 0)).sum

omit [Std.IsLinearOrder P] [DecidableLE P] [LE P] in
theorem sum_mono (xs : Debits P) {p q : P → Bool}
    (h : ∀ a ∈ xs, p a.1 → q a.1) : sumAt xs p ≤ sumAt xs q := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    have ha := h a List.mem_cons_self
    have ht := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    simp only [sumAt,List.map_cons,List.sum_cons] at ht ⊢
    split <;> split <;> first | omega | grind

def due (xs : Debits P) (q : Option P) := sumAt xs (upto q)
def spent (xs : Debits P) (q : Option P) := sumAt xs (inside q)

def cut (xs : Debits P) (b : Nat) :=
  earliest ((xs.map Prod.fst).filter (fun t => decide (b < due xs (some t))))

theorem cut_spec (xs : Debits P) (b : Nat) :
    Best (fun t => t ∈ xs.map Prod.fst ∧ b < due xs (some t)) (cut xs b) := by
  unfold cut
  refine (show Best _ _ from ?_)
  have h := earliest_best ((xs.map Prod.fst).filter (fun t => decide (b < due xs (some t))))
  simpa only [List.mem_filter,decide_eq_true_eq] using h

/-- The open side is empty, or it has a largest paid timestamp. -/
theorem last_before (xs : Debits P) (q : Option P) :
    (∀ a ∈ xs, ¬ inside q a.1) ∨
    ∃ t ∈ xs.map Prod.fst, inside q t ∧ ∀ a ∈ xs, inside q a.1 → a.1 ≤ t := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.map_cons]
    rcases ih with blank | ⟨t,ht,op,hi⟩
    · by_cases h : inside q a.1
      · right
        exact ⟨a.1,List.mem_cons_self,h,by grind⟩
      · left; grind
    · right
      by_cases h : inside q a.1 ∧ t ≤ a.1
      · exact ⟨a.1,List.mem_cons_self,h.1,by grind⟩
      · exact ⟨t,List.mem_cons_of_mem _ ht,op,by grind⟩

theorem paid_open (xs : Debits P) (b : Nat) : spent xs (cut xs b) ≤ b := by
  rcases last_before xs (cut xs b) with blank | ⟨t,ht,op,hi⟩
  · have h := sum_mono xs (p:=inside (cut xs b)) (q:=fun _ => false)
      (fun a ha h => False.elim (blank a ha h))
    have z : sumAt xs (fun _ => false) = 0 := by
      clear blank h
      induction xs <;> simp [sumAt] at *
      assumption
    exact Nat.le_trans h (by rw [z];omega)
  · have h : spent xs (cut xs b) ≤ due xs (some t) :=
      sum_mono xs (fun a ha hv => by simpa [upto] using hi a ha hv)
    apply Nat.le_trans h
    by_cases over : b < due xs (some t)
    · obtain ⟨s,eq,le⟩ := (cut_spec xs b).2 t ⟨ht,over⟩
      simp [eq,inside,le] at op
    · omega

def Sound (H : P → Prop) (probe : Option P → Option P) :=
  ∀ q, Best (fun t => inside q t ∧ H t) (probe q)

def retry (q ans : Option P) := q.isSome && ans.isNone

theorem decision (xs : Debits P) (b : Nat) {H : P → Prop} {m : Option P}
    (opt : Best H m) {probe : Option P → Option P} (h : Sound H probe) :
    let q := cut xs b
    (retry q (probe q) → b < due xs q ∧ due xs q ≤ due xs m) ∧
    (¬ retry q (probe q) → probe q = m) := by
  intro q
  have hp := h q
  have hc : Best (fun t => t ∈ xs.map Prod.fst ∧ b < due xs (some t)) q := cut_spec xs b
  constructor
  · intro hr
    rcases hq : q with _ | s
    · simp [retry,hq] at hr
    · refine ⟨(hc.1 s hq).2,?_⟩
      cases hm : m with
      | none => exact sum_mono xs (by simp [upto])
      | some u =>
        have le : s ≤ u := by
          by_cases g : s ≤ u
          · exact g
          obtain ⟨x,hx,_⟩ := hp.2 u ⟨by simp [inside,hq,g],opt.1 u hm⟩
          simp [retry,hq] at hr; grind
        apply sum_mono
        simp only [upto,decide_eq_true_eq]
        grind
  · intro hr
    apply best_unique _ opt
    refine ⟨fun x hx => (hp.1 x hx).2,?_⟩
    intro y hy
    by_cases hi : inside q y
    · exact hp.2 y ⟨hi,hy⟩
    cases hq : q with
    | none => simp [hq,inside] at hi
    | some s =>
      cases ha : probe q with
      | none => simp [retry,hq] at hr; grind
      | some x =>
        have hx := (hp.1 x ha).1
        simp only [inside,hq,Bool.not_eq_true',decide_eq_false_iff_not] at hi hx
        exact ⟨x,by first | rfl | grind,by grind⟩

def loop (xs : Debits P) (probe : Option P → Option P) : Nat → Nat → Option P × List Nat
  | 0,b => (probe (cut xs b), [spent xs (cut xs b)])
  | k+1,b =>
    let q := cut xs b
    let y := probe q
    let a := spent xs q
    if retry q y then
      let z := loop xs probe k (max (2*b) (due xs q))
      (z.1, a :: z.2)
    else (y,[a])

theorem loop_spec (xs : Debits P) {H : P → Prop} {m : Option P}
    (opt : Best H m) {probe : Option P → Option P} (h : Sound H probe)
    (k b : Nat) (hb : 0 < b) (hk : due xs m ≤ b + k) :
    (loop xs probe k b).1 = m ∧ Doubles (due xs m) b (loop xs probe k b).2 := by
  induction k generalizing b with
  | zero =>
    have h0 : ¬ retry (cut xs b) (probe (cut xs b)) := by
      intro hr
      obtain ⟨h1,h2⟩ := (decision xs b opt h).1 hr
      omega
    exact ⟨(decision xs b opt h).2 h0,.done (paid_open xs b)⟩
  | succ k ih =>
    rw [loop]
    dsimp only
    split
    · rename_i hr
      obtain ⟨h1,h2⟩ := (decision xs b opt h).1 hr
      have step := ih (max (2*b) (due xs (cut xs b))) (by omega) (by omega)
      exact ⟨step.1,.miss (paid_open xs b) h1 h2 step.2⟩
    · rename_i hr
      exact ⟨(decision xs b opt h).2 hr,.done (paid_open xs b)⟩

def scan (xs : Debits P) (probe : Option P → Option P) :=
  loop xs probe (due xs none) 1

theorem scan_spec (xs : Debits P) {H : P → Prop} {m : Option P}
    (opt : Best H m) {probe : Option P → Option P} (h : Sound H probe) :
    (scan xs probe).1 = m ∧ Doubles (due xs m) 1 (scan xs probe).2 := by
  have bound : due xs m ≤ due xs none := sum_mono xs (by simp [upto])
  exact loop_spec xs opt h _ _ (by decide) (by omega)

def receipt (xs : Debits P) {H : P → Prop} {m : Option P}
    (opt : Best H m) {probe : Option P → Option P} (h : Sound H probe) : Run :=
  ⟨due xs m,(scan xs probe).2,(scan_spec xs opt h).2⟩

theorem billed (xs : Debits P) {H : P → Prop} {m : Option P}
    (opt : Best H m) {probe : Option P → Option P} (h : Sound H probe) :
    (scan xs probe).1 = m ∧
    (scan xs probe).2.sum ≤ 1+4*due xs m ∧
    2^(scan xs probe).2.length ≤ max 2 (4*due xs m) := by
  obtain ⟨he,hb⟩ := scan_spec xs opt h
  have h₁ := trial_bound hb
  have h₂ := trial_depth hb
  exact ⟨he,by omega,by omega⟩

#print axioms earliest_best
#print axioms best_unique
#print axioms sum_mono
#print axioms cut_spec
#print axioms last_before
#print axioms paid_open
#print axioms decision
#print axioms loop_spec
#print axioms scan_spec
#print axioms billed
end ParityLocalCut
