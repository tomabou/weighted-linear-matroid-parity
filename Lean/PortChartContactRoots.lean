import PortChartContact

/-! Source labels are independent of how blocks away from the source are oriented. -/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityBare ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
open ForestLine (Touch)
variable {F P : Type} {u : Input F P} {a : Desk F P} {s : Frontline F P}
  {mark : Nat → Option Nat} {w : Books P} {i j x y k : Nat} {d : Diary}
  {L H : List Nat}

open ParityBR ParityBRUnique ParitySenderCuts
variable {r t b : Nat} {c : Cutout} {xs : Nat→List Nat}

open SinglePortStart PortController ParityDefect
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] {sc : Scalars P}
  {z : Frontline F P} {v : Books P} {n m l : Nat}


variable [LT P] [Std.LawfulOrderLT P] {h : Harvest F P}


set_option linter.unusedSectionVars false
open ParityPriceRead (Enc)
open Desk (Response)

theorem Roots.priceSame (v : Roots sc u s) (basis : z.desk.shelf.B=s.desk.shelf.B)
    (same : ∀i∈ends (graph u),z.desk.s.g.h i-z.desk.s.origin =
      s.desk.s.g.h i-s.desk.s.origin) : Roots sc u z := by
  unfold Roots
  rw [basis]
  intro e me one
  obtain ⟨off,price⟩ := v e me one
  refine ⟨off,?_⟩
  intro i mi
  rw [same i (ParityTight.ends_iff.mpr ⟨e,me,mi⟩)]
  exact price i mi

theorem Roots.clock (v : Roots sc u s) (base : Harvest.Present sc u s w) (δ : Lex P) :
    Roots sc u (s.shift δ) := by
  intro e me one
  obtain ⟨off,price⟩ := v e me one
  refine ⟨off,?_⟩
  intro i mi
  have m:=base.speaking me one i mi
  simp only [Frontline.shift,Desk.bump,Book.bump,ParityGuard.advance,m,move]
  rw [show ∀ x y t : Lex P,x-t-(y-t)=x-y by intros;grind]
  exact price i mi

theorem Roots.respond (v : Roots sc u s) (axes : ends (graph u) ⊆ s.desk.shelf.axes)
    (fr : s.desk.shelf.Fresh (s.desk.tag c t b)) (ev : Response) :
    Roots sc u ⟨ev.apply s.desk c t b,ev.next s.desk c b s.mark,s.pool⟩ := by
  cases ev with
  | scrub => exact v
  | swing => exact v
  | fuse =>
    have basis : (s.desk.clip c t b).shelf.B = s.desk.shelf.B :=
      (ForestLine.Executable.Shelf.basis (s:=s.desk.shelf) (d:=s.desk.tag c t b)).1
    apply v.priceSame basis
    intro i mi
    exact congrArg (fun fee=>fee-s.desk.s.origin) (Book.oldAxis fr (axes mi)).1

theorem Roots.awake (v : Roots sc u s) (i j : Nat) : Roots sc u (s.rising i j) := v

theorem Roots.fuseAt (v : Roots sc u s) (base : Station sc u s w)
    (fr : s.desk.shelf.Fresh (s.desk.tag (s.desk.indexedFork i j) t b)) :
    Roots sc u (s.fuseAt i j t b) := by
  have sub : ends (graph u) ⊆ s.desk.shelf.axes :=
    fun _ m=>Desk.realAxis (base.armed.ready.table.part.subset m)
  exact v.respond sub fr (s.desk.route s.mark (s.desk.indexedFork i j))

theorem Roots.next (v : Roots sc u s) (base : Station sc u s w)
    (step : s.next=some z) : Roots sc u z := by
  unfold Frontline.next at step
  cases m : s.desk.meet with
  | none =>
    rw [m] at step
    cases e : s.desk.discover with
    | none => simp [e] at step
    | some ij =>
      obtain ⟨i,j⟩ := ij
      simp only [e,Option.some.injEq] at step
      subst z
      exact v.awake i j
  | some ij =>
    obtain ⟨i,j⟩ := ij
    rw [m] at step
    by_cases eq : s.desk.ancestorAt i=s.desk.ancestorAt j
    · simp only [ite_eq_left eq,Option.some.injEq] at step
      subst z
      exact v.fuseAt base (s.desk.fresh _)
    simp [eq] at step

#print axioms Roots.priceSame
#print axioms Roots.clock
#print axioms Roots.respond
#print axioms Roots.awake
#print axioms Roots.fuseAt
#print axioms Roots.next
end PortChart.Exit
