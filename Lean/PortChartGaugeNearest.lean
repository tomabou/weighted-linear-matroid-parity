import PortChartGaugeFrontier

/-! The last mask written at an interior coordinate is exactly its unique direct child when such a child exists. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {i j k l r t b d : Nat}


namespace Exit
open ForestLine.Executable (Book Desk Fork Cutout Clip)
open ParityProgressWitness (height)
open ParityPivotDual (col)
open ParityOptimal (pop_append dummy_price)
variable {a : Desk F P} {mark : Nat → Option Nat} {c : Cutout}

open ParityGuard (Role move)
open ParityShieldPort (depth)
open ForestLine (Touch)
open ForestLine.Executable (Frontline)
variable {w : Books P} {δ : Lex P}

open ForestLine.Executable.Desk (Response)
open ParityGuard (Closed)
open ParityDefect (single defect)
variable {s z y : Frontline F P} {u₁ u₂ : Books P} {response : Response}

namespace Reopen
open ParityConnectGate (Below Laminar)
open ForestLine.Executable (Roster)
variable {g : ForestLine.Executable.Shelf F}

namespace Gauge
open ForestLine.Executable (Shelf)
open ForestLine.CutShear (triangle shifted)
open ParityProjection (perform turn clears)
open ParityTight (sep_symm)
variable {routes : Nat→List Nat} {origin : Lex P} {x y : Nat}

namespace Heritage
open ForestLine.Executable (Proposal)
open ParityPeelPass (Gate hull Secure Before fix legal same local_change)
open ParityPeelMixed (Away current)
open ParityBR (Graph)
variable {Q : Type} [IntModule Q] [LE Q] [LT Q] {d : Proposal F Q}
  {G : Graph Nat} {A M N : Nat→Nat→F} {rs X Y R C : List Nat}
  {p q : Gate Nat} {ps qs : List (Gate Nat)}
variable {a₀ : Log F} {f : Pick F} {xs ys ks : List Nat}

omit [IntModule P] [LE P] [DecidableLE P] in
theorem Order.antisymmetric (ord : Order w xs) (m : j∈xs) (n : l∈xs)
    (jl : Below w.sets j l) (lj : Below w.sets l j) : j=l := by
  induction xs with
  | nil => contradiction
  | cons z xs ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp ord
    rcases List.mem_cons.mp m with rfl|m₁ <;> rcases List.mem_cons.mp n with rfl|n₁
    · rfl
    · exact False.elim (first _ n₁ lj)
    · exact False.elim (first _ m₁ jl)
    exact ih tail m₁ n₁

omit [IntModule P] [LE P] [DecidableLE P] in
theorem earlier (top : Topology w) (eq : w.cs.reverse=xs++k::ks) (m : j∈w.cs)
    (ne : j≠k) (jk : Below w.sets j k) : j∈xs ∧ j∉k::ks := by
  have ord := top.order
  rw [eq] at ord
  have no : j∉k::ks := by
    intro n
    have inKs := (List.mem_cons.mp n).resolve_left ne
    exact (List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1 j inKs jk
  have n := List.mem_reverse.mpr m
  rw [eq] at n
  exact ⟨(List.mem_append.mp n).resolve_right no,no⟩

omit [IntModule P] [LE P] [DecidableLE P] in
theorem nearest (top : Topology w) (eq : w.cs.reverse=xs++k::ks)
    (active : w.sets k i=true) (hi : Maximal w xs i j) : Child w j k := by
  have ord := top.order
  rw [eq] at ord
  have sub : xs⊆w.cs := by
    intro l m
    exact List.mem_reverse.mp (eq.symm ▸ (List.mem_append_left (k::ks) m))
  have m : k∈w.cs :=
    List.mem_reverse.mp (eq.symm ▸ (List.mem_append_right xs (List.mem_cons_self (a:=k) (l:=ks))))
  have n := sub hi.seen
  have e := (List.pairwise_append.mp ord).2.2 _ hi.seen _ List.mem_cons_self
  refine ⟨n,?_,prior top.lam m n e active hi.active,?_⟩
  · intro h
    subst j
    exact e (fun _ b=>b)
  intro l ml jl lk
  by_cases ne : l=k
  · exact .inr ne
  have seen := (earlier top eq ml ne lk).1
  exact .inl (Order.antisymmetric (List.pairwise_append.mp ord).1 seen hi.seen
    (hi.max _ seen (jl _ hi.active)) jl)

variable [DecidableEq P]

omit [LE P] [DecidableLE P] in
theorem visible (top : Topology w) (eq : w.cs.reverse=xs++k::ks)
    (now : Current w xs a₀) (f : Pick F) (active : w.sets k i=true) :
    a₀.visible i=true ↔ ∀j,Child w j k→w.sets j i=true→
      i∈(write w f a₀ (k::ks)).table j := by
  rcases now i with ⟨bit,no⟩|⟨j,high,yes⟩
  · refine ⟨?_,fun _=>bit⟩
    intro _ j child old
    have seen := (earlier top eq child.key child.ne child.below).1
    exact False.elim (Bool.false_ne_true ((no _ seen).symm.trans old))
  have child := nearest top eq active high
  have off := (earlier top eq child.key child.ne child.below).2
  have kept := retained w f a₀ off
  constructor
  · intro h l c insideL
    have eq₁ := c.unique top.lam child insideL high.active
    rw [eq₁,kept]
    exact yes.mp h
  intro h
  have inJ := h j child high.active
  rw [kept] at inJ
  exact yes.mpr inJ

#print axioms nearest
#print axioms visible
end Heritage
end Gauge
end Reopen
end Exit
end PortChart

