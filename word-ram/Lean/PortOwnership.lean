import FiveStoreBudget
import StencilGraft

/-! A sparse descriptor is allowed to be stale only in its coefficient:
its owner must always be a named maximal donor for the target. The
logical relation over slot labels is external; no runtime dictionary of
allowed pairs is supplied. -/
namespace PortOwnership
open Lean.Grind FiveStore
open FiveStoreBudget (rotate tick)
open StencilGraft (op)

abbrev Rules := Nat → Nat → Prop
def Single (a : Rules) := ∀ i d e, a i d → a i e → d = e
def Free (a : Rules) (d : Nat) := ∀ e, ¬a d e
def Claims (a : Rules) (d : Nat) (H : List Nat) := ∀ i ∈ H, a i d
def Named (block : Nat → Nat) (mark : Nat → Option Nat) : Rules :=
  fun i d => i ≠ d ∧ mark (block i) = some d

theorem single (block mark) : Single (Named block mark) :=
  fun _ _ _ x y => Option.some.inj (x.2.symm.trans y.2)

theorem free {block : Nat → Nat} {mark : Nat → Option Nat} {d : Nat}
    (hd : mark (block d) = some d) : Free (Named block mark) d :=
  fun _ h => h.1 (Option.some.inj (hd.symm.trans h.2))

/-- `name` is allowed to recycle inactive labels. Only live labels need
to be injectively represented, and both endpoints of a claim must be live. -/
def Lift (live : Nat → Prop) (name : Nat → Nat) (a : Rules) : Rules :=
  fun i d => ∃ j e, live j ∧ live e ∧ name j = i ∧ name e = d ∧ a j e

variable {a b : Rules} {live : Nat → Prop} {name : Nat → Nat}
  {F : Type} {s z : Store F} {d r w j : Nat} {H : List Nat} {col : Bool}

theorem Single.lift (h : Single a)
    (inj : ∀ i k, live i → live k → name i = name k → i = k) :
    Single (Lift live name a) := by
  rintro _ _ _ ⟨i,d,hi,_,rfl,rfl,u⟩ ⟨k,e,hk,_,same,rfl,v⟩
  cases inj k i hk hi same
  exact congrArg name (h i d e u v)

theorem Free.lift (h : Free a d) (hd : live d)
    (inj : ∀ i k, live i → live k → name i = name k → i = k) :
    Free (Lift live name a) (name d) := by
  rintro _ ⟨i,e,hi,_,same,_,u⟩
  cases inj i d hi hd same
  exact h _ u

theorem Claims.lift (h : Claims a d H) (hd : live d) (inH : ∀ i ∈ H, live i) :
    Claims (Lift live name a) (name d) (H.map name) := by
  intro y hy
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
  exact ⟨_,_,inH i hi,hd,rfl,rfl,h i hi⟩

def Slots (m : Sparse F) (a : Rules) := ∀ i d c, m i = some (d,c) → a i d

structure Owned (s : Store F) (a : Rules) : Prop where
  left : Slots s.left a
  right : Slots s.right a

variable {m : Sparse F}

theorem Slots.safe (h : Slots m a) (single : Single a)
    (free : Free a d) (claim : Claims a d H) : Safe m d H := by
  refine ⟨?_,fun hd => free d (claim d hd),?_⟩
  · cases e : m d with
    | none => rfl
    | some p =>
      rcases p with ⟨k,c⟩
      exact False.elim (free k (h d k c e))
  intro i hi
  cases e : m i with
  | none => rfl
  | some p =>
    rcases p with ⟨k,c⟩
    exact single i k d (h i k c e) (claim i hi)

theorem Owned.safeLeft (h : Owned s a) (single : Single a) (free : Free a d)
    (claim : Claims a d H) : Safe s.left d H := h.left.safe single free claim

theorem Owned.safeRight (h : Owned s a) (single : Single a) (free : Free a d)
    (claim : Claims a d H) : Safe s.right d H := h.right.safe single free claim

theorem Owned.initial (A : Mat F) : Owned (FiveStore.initial A) a :=
  ⟨(fun _ _ _ h => by cases h),(fun _ _ _ h => by cases h)⟩

theorem Slots.mono (h : Slots m a) (sub : ∀ i d, a i d → b i d) : Slots m b :=
  fun i d c p => sub _ _ (h i d c p)

theorem Owned.mono (h : Owned s a) (sub : ∀ i d, a i d → b i d) : Owned s b :=
  ⟨h.left.mono sub,h.right.mono sub⟩

variable [Field F]

theorem Slots.after (h : Slots m a) (claim : Claims a d H) (v : Vec F) :
    Slots (push m d H v) a := by
  intro i e c eq
  unfold push at eq
  split at eq
  · rename_i hi
    cases eq
    exact claim i hi
  exact h i e c eq

omit [Field F] in
theorem Slots.remove (h : Slots m a) (sub : ∀ i e, a i e → e≠d → b i e) :
    Slots (clear m d) b := by
  intro i e c eq
  unfold clear at eq
  cases k : m i with
  | none => rw [k] at eq; contradiction
  | some p =>
    rcases p with ⟨l,v⟩
    rw [k] at eq
    change (if l=d then none else some (l,v)) = some (e,c) at eq
    split at eq
    · contradiction
    rename_i ne
    cases eq
    exact sub _ _ (h i _ _ k) ne

theorem Owned.rotate (h : Owned s a) (w : Nat) : Owned (FiveStoreBudget.rotate w s).1 a := by
  unfold FiveStoreBudget.rotate
  split
  · exact .initial _
  exact h

theorem Owned.retireRow (h : Owned s a) (sub : ∀ i e, a i e → e≠d → b i e)
    (right : Slots s.right b) : Owned (FiveStore.retireRow s d) b :=
  ⟨h.left.remove sub,right⟩

theorem Owned.retireCol (h : Owned s a) (sub : ∀ i e, a i e → e≠d → b i e)
    (left : Slots s.left b) : Owned (FiveStore.retireCol s d) b :=
  ⟨left,h.right.remove sub⟩

variable [DecidableEq F]

/-- Successful sparse graft, with the guard derived from assignments and
one nonzero pivot, not assumed as a certificate of successful execution. -/
theorem Owned.graft (h : Owned s a) (single : Single a) (free : Free a d)
    (claim : Claims a d H)
    (nz : (if col then eval s r d else eval s d r) ≠ 0) :
    ∃ z, step s (op F col d r H) = some z ∧ Owned z a ∧ width z = width s := by
  cases col with
  | true =>
    change eval s r d ≠ 0 at nz
    have g := h.safeRight single free claim
    refine ⟨cols s d H (colCoeff (eval s) d r H),?_,⟨h.left,h.right.after claim _⟩,?_⟩
    · change step s (.col d r H) = _
      rw [step]
      split
      · rfl
      rename_i hno
      exact False.elim (hno ⟨g,nz⟩)
    simp only [width,cols,List.length_map]
  | false =>
    change eval s d r ≠ 0 at nz
    have g := h.safeLeft single free claim
    refine ⟨rows s d H (rowCoeff (eval s) d r H),?_,⟨h.left.after claim _,h.right⟩,?_⟩
    · change step s (.row d r H) = _
      rw [step]
      split
      · rfl
      rename_i hno
      exact False.elim (hno ⟨g,nz⟩)
    simp only [width,rows,List.length_map]

theorem Owned.grafted (h : Owned s a) (claim : Claims a d H)
    (ok : step s (op F col d r H) = some z) : Owned z a := by
  cases col with
  | true =>
    change step s (.col d r H) = _ at ok
    rw [step] at ok
    split at ok
    · cases ok
      exact ⟨h.left,h.right.after claim _⟩
    contradiction
  | false =>
    change step s (.row d r H) = _ at ok
    rw [step] at ok
    split at ok
    · cases ok
      exact ⟨h.left.after claim _,h.right⟩
    contradiction

#print axioms Owned.graft
#print axioms Single.lift
#print axioms Slots.remove
end PortOwnership

