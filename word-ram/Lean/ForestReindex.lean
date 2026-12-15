import ForestClassification

/-!
Keep the unchanged cards, including the reversed ones whose parent
has just been absorbed. Install the new positive card with the full
computed candidate list and precisely the old physical heights on
that list. No changes to the digit basis or the price observer.
-/
namespace ForestChain.Node
open Lean.Grind ParityPrice ParityCode
variable {A B : Nat → Prop} {ls : List Nat} {σ : Nat → Int} (n : Node Nat ls A)
  (sub : ∀ i, A i → B i)

def region (sub : ∀ i, A i → B i) : Node Nat ls B where
  live := n.live
  tag := n.tag
  good := fun x m => (n.good x m).weaken sub
  sep := n.sep

theorem regionNormal (norm : n.Normal σ) : (n.region sub).Normal σ :=
  fun x v => (norm x v).weaken sub

variable {P : Type} [IntModule P] [LE P] {sc : Scalars P}
  {f g : Nat → Lex P} {x y : Lex P}

theorem regionPrice (p : n.Price sc f x)
    (live : ∀ i, n.live i → g i = f i) (eq : y = x) :
    (n.region sub).Price sc g y := by
  intro i m
  rw [live i m,eq]
  exact p i m

#print axioms regionNormal
#print axioms regionPrice

end ForestChain.Node

namespace ForestLine.Executable.Book.Plan
open Lean.Grind ParityPrice ParityCode ParityGuard ForestChain
variable {P : Type} [IntModule P] [LE P] {s : Book P} {c : Cutout}
  {t d i j k r : Nat} {sc : Scalars P}
  (a : s.Plan c t d) (h : s.Catalogue sc)
include a h

theorem inputEq {z : Option Nat} (alive : ∀ x, z = some x → s.g.role x = .plus) :
    (s.fold c t d).input z = s.input z := by
  cases z with
  | none => rfl
  | some x => exact a.oldHeight (h.candidate (alive x rfl))

theorem install {A : Nat → Prop} {n : Node Nat s.ls A} (m : s.Bundle sc c A n) :
    (s.fold c t d).Card sc (s.tipKey c) := by
  let sub : ∀ i, A i → (s.fold c t d).Own (s.tipKey c) i :=
    fun i v => (a.ownLeader i).mpr ((m.area i).mp v)
  have before : (s.fold c t d).prev (s.tipKey c) = s.before c := ite_eq_left rfl
  have gate : (s.fold c t d).gate (s.tipKey c) = d := ite_eq_left rfl
  refine .inl ⟨n.region sub,fun i => (m.names i).trans (a.atLeader h i).symm,?_,?_,?_⟩
  · intro i
    rw [a.leaderPorts,before,gate]
    exact or_congr (m.names i).symm Iff.rfl
  · rw [before]
    exact n.regionPrice sub m.price (fun i v => a.oldHeight ((m.names _).mp v).1)
      (a.inputEq h (fun _ e => (a.incoming _ e).1))
  rw [before]
  exact fun e => n.regionNormal sub (m.normal e)

theorem other (out : ¬s.activeKey c k) (m : s.At k i) :
    (s.fold c t d).Card sc k := by
  have old : s.Card sc k := m.2 ▸ h.card i m.1
  have before : (s.fold c t d).prev k = s.prev k := ite_eq_right (a.away out)
  have gate : (s.fold c t d).gate k = s.gate k := ite_eq_right (a.away out)
  let sub : ∀ i, s.Own k i → (s.fold c t d).Own k i := fun j => (a.ownOld out j).mpr
  rcases old with ⟨n,u⟩ | ⟨z,n,u⟩
  · refine .inl ⟨n.region sub,fun j => (u.names _).trans (a.atOld h out j).symm,?_,?_,?_⟩
    · intro j
      rw [a.oldPorts out,u.ports,before,gate]
      rfl
    · rw [before]
      exact n.regionPrice sub u.price
        (fun j v => a.oldHeight (h.candidate ((u.names j).mp v).1))
        (a.inputEq h (fun r e => (h.parent i r m.1 (m.2.symm ▸ e)).1))
    rw [before]
    exact fun e => n.regionNormal sub (u.normal e)
  refine .inr ⟨z,n.region sub,by rw [before]; exact u.parent,
    fun j => (a.atOld h out j).trans (u.names _),?_,u.stem,?_,?_,n.regionNormal sub u.normal⟩
  · intro j
    exact (a.oldPorts out j).trans (u.ports j)
  · rw [gate]; exact u.entry
  have label := h.candidate ((u.names z).mpr rfl).1
  exact n.regionPrice sub u.price
    (fun j v => a.oldHeight ((u.ports j).mpr (.inl v)).1)
    (congrArg Neg.neg (a.oldHeight label))

#print axioms inputEq
#print axioms install
#print axioms other

end ForestLine.Executable.Book.Plan
