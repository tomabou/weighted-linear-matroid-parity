import ParityBud

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
# Verifying all inter-endpoint prices by differences
Use one precomputed list of changed cuts between successive rows. This list
is independent of the column. The order may be untrusted. Correct for any
order, with at most two changes per cut if each cut occupies one interval.
-/
namespace ParitySweep
open Lean.Grind ParityBud
variable {V J P : Type}

def changes (s : J → V → Bool) (cs : List J) (u x : V) : List J :=
  cs.filter (fun j => s j u != s j x)

def prepare (s : J → V → Bool) (cs : List J) (u : V) :
    List V → List (V × List J)
  | [] => []
  | x::xs => (x,changes s cs u x)::prepare s cs x xs

def flips (a : V → Bool) (u : V) : List V → Nat
  | [] => 0
  | x::xs => (if a u = a x then 0 else 1) + flips a x xs

def volume (p : List (V × List J)) := (p.map (fun e => e.2.length)).sum

theorem changes_len (s : J → V → Bool) (cs : List J) (u x : V) :
    (changes s cs u x).length =
      (cs.map (fun j => if s j u = s j x then 0 else 1)).sum := by
  unfold changes
  induction cs with
  | nil => rfl
  | cons j cs ih =>
    by_cases h : s j u = s j x <;> simp [h,ih,Nat.add_comm]

theorem volume_eq (s : J → V → Bool) (cs : List J) (u : V) (xs : List V) :
    volume (prepare s cs u xs) = (cs.map (fun j => flips (s j) u xs)).sum := by
  induction xs generalizing u with
  | nil =>
    induction cs with
    | nil => rfl
    | cons j cs ih =>
      simp only [List.map_cons,List.sum_cons,flips,Nat.zero_add]
      exact ih
  | cons x xs ih =>
    change (changes s cs u x).length + volume (prepare s cs x xs) = _
    rw [changes_len, ih]
    clear ih
    induction cs with
    | nil => rfl
    | cons j cs ih =>
      simp only [List.map_cons,List.sum_cons,flips] at ih ⊢
      omega

theorem volume_le (s : J → V → Bool) (cs : List J) (u : V) (xs : List V)
    (h : ∀ j ∈ cs, flips (s j) u xs ≤ 2) :
    volume (prepare s cs u xs) ≤ 2 * cs.length := by
  rw [volume_eq]
  induction cs with
  | nil => exact Nat.le_refl _
  | cons j cs ih =>
    have h₁ := h j List.mem_cons_self
    have h₂ := ih (fun i hi => h i (List.mem_cons_of_mem j hi))
    rw [List.map_cons,List.sum_cons,List.length_cons]
    omega

theorem constant_run (a : V → Bool) (u : V) (pre post : List V) (b : Bool)
    (all : ∀ x ∈ pre, a x = b) (hu : a u = b) :
    ∃ v, a v = b ∧ flips a u (pre++post) = flips a v post := by
  induction pre generalizing u with
  | nil => exact ⟨u,hu,rfl⟩
  | cons x xs ih =>
    have hx := all x List.mem_cons_self
    obtain ⟨v,hv,eq⟩ := ih x (fun y hy => all y (List.mem_cons_of_mem x hy)) hx
    exact ⟨v,hv,by simp only [List.cons_append,flips,hu,hx,↓reduceIte,Nat.zero_add,eq]⟩

theorem run_entry (a : V → Bool) (u : V) (pre post : List V) (b : Bool)
    (all : ∀ x ∈ pre, a x = b) :
    ∃ v, flips a u (pre++post) ≤ 1 + flips a v post := by
  cases pre with
  | nil => exact ⟨u,by simp⟩
  | cons x xs =>
    obtain ⟨v,_,eq⟩ := constant_run a x xs post b
      (fun y hy => all y (List.mem_cons_of_mem x hy)) (all x List.mem_cons_self)
    refine ⟨v,?_⟩
    rw [List.cons_append,flips,eq]
    split <;> omega

def interval (a : V → Bool) (rows : List V) : Prop :=
  ∃ p q r, rows = p++(q++r) ∧ (∀ x ∈ p, a x = false) ∧
    (∀ x ∈ q, a x = true) ∧ (∀ x ∈ r, a x = false)

theorem interval_flips (a : V → Bool) (u : V) (xs : List V)
    (h : interval a (u::xs)) : flips a u xs ≤ 2 := by
  obtain ⟨p,q,r,he,hp,hq,hr⟩ := h
  have small : ∀ y, flips a y r ≤ 1 := by
    intro y
    have ⟨v,e⟩ := run_entry a y r [] false hr
    simpa [flips] using e
  cases p with
  | nil =>
    obtain ⟨v,e⟩ := run_entry a u q r true hq
    rw [List.nil_append] at he
    rw [←he,flips,if_pos rfl,Nat.zero_add] at e
    have := small v
    omega
  | cons z zs =>
    rw [List.cons_append,List.cons.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    obtain ⟨v,_,eq⟩ := constant_run a u zs (q++r) false
      (fun y hy => hp y (List.mem_cons_of_mem u hy)) (hp u List.mem_cons_self)
    obtain ⟨t,e⟩ := run_entry a v q r true hq
    have := small t
    omega

variable [IntModule P]
def advance (s : J → V → Bool) (q : J → P) (cs : List J) (u x y : V) (b : P) :=
  b + sep s q cs x y - sep s q cs u y

theorem update_eq (s : J → V → Bool) (q : J → P) (cs : List J) (u x y : V) :
    advance s q (changes s cs u x) u x y (sep s q cs u y) = sep s q cs x y := by
  unfold advance changes
  induction cs with
  | nil => simp only [List.filter_nil,sep]; grind
  | cons j cs ih =>
    by_cases h : s j u = s j x
    · simp only [List.filter_cons, h, bne_self_eq_false,Bool.false_eq_true,↓reduceIte,sep]
      grind
    · have hh : (s j u != s j x) = true := by simp [h]
      simp only [List.filter_cons,hh,↓reduceIte,sep]
      grind

def scan (s : J → V → Bool) (q : J → P) (ok : V → V → P → Bool)
    (y u : V) (b : P) : List (V × List J) → Bool
  | [] => true
  | (x,hs)::tail =>
    let d := advance s q hs u x y b
    ok x y d && scan s q ok y x d tail

theorem scan_iff (s : J → V → Bool) (q : J → P) (cs : List J)
    (ok : V → V → P → Bool) (y u : V) (xs : List V) :
    scan s q ok y u (sep s q cs u y) (prepare s cs u xs) = true ↔
      ∀ x ∈ xs, ok x y (sep s q cs x y) = true := by
  induction xs generalizing u with
  | nil => simp [prepare,scan]
  | cons x xs ih =>
    simp only [prepare,scan,update_eq,Bool.and_eq_true,ih,List.forall_mem_cons]

def sweep (s : J → V → Bool) (q : J → P) (cs : List J)
    (ok : V → V → P → Bool) (rows cols : List V) : Bool :=
  match rows with
  | [] => true
  | u::xs =>
    let p := prepare s cs u xs
    cols.all fun y =>
      let b := sep s q cs u y
      ok u y b && scan s q ok y u b p

theorem sweep_iff (s : J → V → Bool) (q : J → P) (cs : List J)
    (ok : V → V → P → Bool) (rows cols : List V) :
    sweep s q cs ok rows cols = true ↔ ∀ x ∈ rows, ∀ y ∈ cols, ok x y (sep s q cs x y) = true := by
  cases rows with
  | nil => simp [sweep]
  | cons u xs =>
    simp only [sweep,List.all_eq_true,Bool.and_eq_true,scan_iff,List.forall_mem_cons]
    exact ⟨fun h => ⟨fun y hy => (h y hy).1, fun x hx y hy => (h y hy).2 x hx⟩,
      fun h y hy => ⟨h.1 y hy,fun x hx => h.2 x hx y hy⟩⟩

#print axioms changes_len
#print axioms volume_eq
#print axioms volume_le
#print axioms constant_run
#print axioms run_entry
#print axioms interval_flips
#print axioms update_eq
#print axioms scan_iff
#print axioms sweep_iff
end ParitySweep
