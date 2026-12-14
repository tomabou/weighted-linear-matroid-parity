import TerminalOddCertificate
import ParityPenalty
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Finite executable checker for TerminalOddCertificate. The two inverse witnesses
and the solution of the dummy system are supplied as finite lookup functions.
The verifier does not enumerate any competing basis and carries no search log.
The final test contains a dummy pair but no cut at all.
-/
namespace TerminalOddCheck
open Lean.Grind ParityLayout ParityRank ParityBridge ParityBud ParityTerminal
open ParityCheck (restrict left inverse_independent)

variable {V R F P J : Type} [Field F] [DecidableEq V]

structure Data (R V F P J : Type) where
  N : Pairs V
  cuts : List J
  aux : Pairs V
  M : V → V → F
  K : V → V → F
  origInv : V → R → F
  dummyInv : V → V → F
  a : V → P
  q : J → P
  s : J → V → Bool

variable [IntModule P] [LE P] [DecidableLE P] [DecidableEq P] [DecidableEq F]

def accept (A : R → V → F) (rs : List R) (G : Pairs V) (w : V × V → P)
    (B : Pairs V) (z : Data R V F P J) : Bool :=
  let X := ends B
  let Y := ends z.N
  let D := dr z.aux
  let E := dc z.aux
  let M := restrict z.M (X++D) (Y++E)
  decide (G.Perm (B++z.N) ∧ (X++Y++ends z.aux).Nodup ∧
    X.length = rs.length ∧ X.Nodup ∧ E.Nodup ∧
    (∀ x ∈ X, ∀ y ∈ X, left A z.origInv rs x y = if x=y then (1:F) else 0) ∧
    (∀ x ∈ E, ∀ y ∈ E, left M z.dummyInv D x y = if x=y then (1:F) else 0) ∧
    (∀ x ∈ D, ∀ y ∈ Y, mv M E (fun d => z.K d y) x = M x y) ∧
    (∀ i ∈ rs, ∀ y ∈ Y, mv A X (fun x => sch M z.K E x y) i = A i y) ∧
    (∀ j ∈ z.cuts, ∀ e ∈ B++z.N, z.s j e.1 = z.s j e.2) ∧
    (∀ j ∈ z.cuts, pop (z.s j) (ends z.aux) % 2 = 1) ∧
    (∀ j ∈ z.cuts, 0 ≤ z.q j) ∧
    (∀ e ∈ B, z.a e.1 + z.a e.2 = -(w e)) ∧
    (∀ e ∈ z.N, z.a e.1 + z.a e.2 = w e) ∧
    (∀ x ∈ X++D, ∀ y ∈ Y++E, M x y ≠ 0 →
        sep z.s z.q z.cuts x y ≤ z.a x + z.a y) ∧
    price z.a (ends z.aux) = price z.q z.cuts)

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem sound (A : R → V → F) (rs : List R) (G : Pairs V) (w : V × V → P)
    (B : Pairs V) (z : Data R V F P J) (ha : accept A rs G w B z = true) :
    Minimum A rs G w B := by
  let X := ends B
  let Y := ends z.N
  let D := dr z.aux
  let E := dc z.aux
  let M := restrict z.M (X++D) (Y++E)
  unfold accept at ha
  dsimp only at ha
  obtain ⟨part,nd,sz,xd,ed,invA,invD,solve,real,rc,oc,nn,df1b,df1n,df2,paid⟩ :=
    _root_.of_decide_eq_true ha
  have ba : Basis A rs X := ⟨sz,xd,inverse_independent _ _ _ _ xd invA⟩
  have bd : Free M D E := inverse_independent _ _ _ _ ed invD
  have rep : Represents A rs X Y D E M z.K := ⟨bd,solve,real⟩
  have full : ∀ x y, M x y ≠ 0 → sep z.s z.q z.cuts x y ≤ z.a x + z.a y := by
    intro x y h
    by_cases hxy : x ∈ X++D ∧ y ∈ Y++E
    · exact df2 x hxy.1 y hxy.2 h
    · exact False.elim (h (if_neg hxy))
  exact TerminalOddCertificate.minimum (J:=J) ⟨z.N,z.cuts,z.aux,M,z.K,part,nd,ba,rep,
    z.a,z.q,z.s,rc,oc,nn,df1b,df1n,full,paid⟩

open ParityPenalty ParityEnumerate

/-- Applies to padded instances, for either output. -/
theorem decoded (A : V → V → F) (rs : List V) (G U B : Pairs V)
    (w : V × V → P) (H : P) (hd : ∀ e ∈ G, e ∉ U)
    (big : radius G w + radius G w < H)
    (z : Data V V F P J) (ok : accept A rs (G++U) (extend U w H) B z = true) :
    Correct A rs G w (decode G U w H B) := by
  rcases decoded_minimum A rs G U B w H hd big (sound _ _ _ _ _ _ ok) with
    ⟨he,hm⟩ | ⟨he,hn⟩
  · rw [he]; exact hm
  · rw [he]; exact hn

def eg : Nat → Nat → Rat := fun i j => if j=i+2 then 1 else 0

def proof : Data Nat Nat Rat Int Nat where
  N := [(0,1)]
  cuts := []
  aux := [(4,5)]
  M := fun x y => if x=4 ∧ y=5 then 1 else 0
  K := fun _ _ => 0
  origInv := fun x i => if x=i+2 then 1 else 0
  dummyInv := fun x y => if x=5 ∧ y=4 then 1 else 0
  a := fun x => if x=2 then -1 else if x=3 then -2 else 0
  q := fun _ => 0
  s := fun _ _ => false

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem example_checked :
    accept eg [0,1] ([(0,1)]++[(2,3)]) (extend [(2,3)] (fun _ => 0) 3) [(2,3)] proof =
      true := by decide +kernel

theorem example_correct :
    Correct eg [0,1] [(0,1)] (fun _ => (0 : Int)) none := by
  have h := decoded eg [0,1] [(0,1)] [(2,3)] [(2,3)] (fun _ => (0:Int)) 3
    (by simp) (by decide) proof example_checked
  exact h

#print axioms sound
#print axioms decoded
#print axioms example_checked
#print axioms example_correct
end TerminalOddCheck
