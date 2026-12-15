import PortChartGaugeLocate

/-! An inactive interior coordinate may contact its own bud but cannot acquire a new exterior edge in the two normalization passes. This lemma does not assume tightness to the bud. -/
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

def Silent (M : Nat→Nat→F) (p : Gate Nat) (i : Nat) :=
  (∀ j,¬ParityPeelPass.inside p j→j≠p.col→M i j=0) ∧
  (∀ j,¬ParityPeelPass.inside p j→j≠p.row→M j i=0)

def Cloaked (M : Nat→Nat→F) (X Y : List Nat) (p : Gate Nat) (i : Nat) :=
  (i∈X→∀j∈Y,¬ParityPeelPass.inside p j→j≠p.col→M i j=0) ∧
  (i∈Y→∀j∈X,¬ParityPeelPass.inside p j→j≠p.row→M j i=0)

theorem compare (ord : ps.Pairwise Before) (mp : p∈ps) (mq : q∈ps) (ne : p≠q) :
    Before p q ∨ Before q p := by
  induction ps with
  | nil => contradiction
  | cons z ps ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp ord
    rcases List.mem_cons.mp mp with rfl|mp₁ <;> rcases List.mem_cons.mp mq with rfl|mq₁
    · contradiction
    · exact .inl (first _ mq₁)
    · exact .inr (first _ mp₁)
    exact ih tail mp₁ mq₁

variable (silent : Silent M p i)
include silent

omit [DecidableEq F] in
theorem Silent.later (b : Before p q) (paid : ParityPeelPass.Pivot M q) :
    Silent (fix M q) p i := by
  constructor
  · intro j out ne
    rw [same paid _ _ (.inl (silent.1 _ b.outC b.col))]
    exact silent.1 _ out ne
  intro j out ne
  rw [same paid _ _ (.inr (silent.2 _ b.outR b.row))]
  exact silent.2 _ out ne

omit [DecidableEq F] in
theorem Silent.laterList (b : ∀q∈qs,Before p q) (l : legal M qs) :
    Silent (ParityPeelPass.run M qs) p i := by
  induction qs generalizing M with
  | nil => exact silent
  | cons q qs ih =>
    exact ih (silent.later (b _ List.mem_cons_self) l.1)
      (fun _ m=>b _ (List.mem_cons_of_mem _ m)) l.2

omit [DecidableEq F] in
theorem Silent.earlier (side : ParityPeelPass.inside p i) (b : Before q p) (sec : Secure M q) :
    Silent (fix M q) p i := by
  constructor
  · intro j out ne
    by_cases eq : fix M q i j=M i j
    · exact eq.trans (silent.1 _ out ne)
    obtain ⟨a,b₁⟩:=local_change sec eq
    exact False.elim (out ((b.same _ _ b₁ a).trans side))
  intro j out ne
  by_cases eq : fix M q j i=M j i
  · exact eq.trans (silent.2 _ out ne)
  obtain ⟨a,b₁⟩:=local_change sec eq
  exact False.elim (out ((b.same _ _ a b₁).trans side))

omit [DecidableEq F] in
theorem Silent.own (side : ParityPeelPass.inside p i) (sec : Secure M p) :
    Silent (fix M p) p i := by
  have z := sec.2
  constructor
  · intro j out ne
    by_cases e : p.tipRow=true
    · rw [ite_eq_left e] at z
      have m : p.mark j=false := Bool.eq_false_iff.mpr (fun d=>out (d.trans e.symm))
      exact (same sec.1 _ _ (.inr (z _ m ne))).trans (silent.1 _ out ne)
    rw [ParityPeelPass.value_fix sec.1,ite_eq_right _,silent.1 _ out ne]
    unfold ParityPeelPass.useR ParityPeelPass.useC
    unfold ParityPeelPass.inside at side out
    have u := Bool.eq_false_iff.mpr e
    grind only
  intro j out ne
  by_cases e : p.tipRow=true
  · rw [ParityPeelPass.value_fix sec.1,ite_eq_right _,silent.2 _ out ne]
    unfold ParityPeelPass.useR ParityPeelPass.useC
    unfold ParityPeelPass.inside at side out
    grind only
  rw [ite_eq_right e] at z
  have m : p.mark j=true := by
    unfold ParityPeelPass.inside at out
    rw [Bool.eq_false_iff.mpr e] at out
    cases e : p.mark j <;> grind only
  exact (same sec.1 _ _ (.inl (z _ m ne))).trans (silent.2 _ out ne)


omit [DecidableEq F] in
theorem Silent.oldList (side : ParityPeelPass.inside p i)
    (sec : ∀q∈ps,Secure M q) (order : ps.Pairwise (fun x y=>Before y x))
    (cmp : ∀ q∈ps,q=p ∨ Before p q ∨ Before q p) :
    Silent (ParityPeelPass.run M ps) p i := by
  induction ps generalizing M with
  | nil => exact silent
  | cons q ps ih =>
    obtain ⟨tail,rest⟩ := List.pairwise_cons.mp order
    have good := sec q List.mem_cons_self
    apply ih _ (fun z hz=>ParityPeelPass.keep_tip (tail z hz)
      (sec _ (List.mem_cons_of_mem _ hz)) good.1) rest
      (fun z hz=>cmp _ (List.mem_cons_of_mem _ hz))
    rcases cmp _ List.mem_cons_self with rfl|b|b
    · exact silent.own side good
    · exact silent.later b good.1
    exact silent.earlier side b good

omit [DecidableEq F] in
theorem Silent.repair (side : ParityPeelPass.inside p i)
    (sec : ∀q∈ps,Secure M q) (order : (ps++qs).Pairwise Before)
    (legal₀ : legal M (ParityPeelMixed.program ps qs)) (mem : p∈ps) :
    Silent (ParityPeelPass.run M (ParityPeelMixed.program ps qs)) p i := by
  rw [ParityPeelMixed.program,List.reverse_append,←List.append_assoc] at legal₀ ⊢
  rw [ParityPeelPass.append]
  have first := ParityShieldPass.legal_head legal₀
  obtain ⟨prev,_,cross⟩ := List.pairwise_append.mp order
  have later : ∀ q∈ps,∀r∈qs++qs.reverse,Before q r :=
    fun q n r h=>cross q n r (by simpa using h)
  refine (silent.laterList (later p mem) first).oldList side
    (fun q m=>ParityPeelPass.earlier (later q (List.mem_reverse.mp m))
      (sec _ (List.mem_reverse.mp m)) first) (List.pairwise_reverse.mpr prev) ?_
  intro q mq
  have t := List.mem_reverse.mp mq
  by_cases eq : q=p
  · exact .inl eq
  exact .inr (compare prev mem t (Ne.symm eq))

#print axioms Silent.laterList
#print axioms Silent.earlier
#print axioms Silent.own
#print axioms Silent.repair
end Heritage
end Gauge
end Reopen
end Exit
end PortChart

