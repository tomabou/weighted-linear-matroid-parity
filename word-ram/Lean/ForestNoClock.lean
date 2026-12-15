import ForestFrontline

/-!
# Termination and actual candidate-query bound without a successor oracle

DFS ranks, closure witnesses, and unchosen nodes do not occur in the
runner. The charge is the length of the materializable address lists,
including both complete scans at the last state. It is not a bound on
the entire machine cost of pricing or pivoting, nor on the scalar
implementation of the dictionary.
-/
namespace ForestLine.Executable.Frontline
open Lean.Grind ParityPrice ParityCode ParityGuard ParitySenderTrack
variable {R F P : Type} {s t u : Frontline F P}
  [Field F] [IntModule P] [LE P] [DecidableEq F] [DecidableEq P]
  {sc : Scalars P} {A : R → Nat → F} {rs : List R} {xs : List Nat}

structure Answer (F P : Type) where
  last : Frontline F P
  scans : Nat
  queries : Nat

def loop : Nat → Frontline F P → Answer F P
  | 0,s => ⟨s,0,0⟩
  | n+1,s =>
    match s.next with
    | none => ⟨s,1,s.spent⟩
    | some t =>
      let b := loop n t
      ⟨b.last,b.scans+1,s.spent+b.queries⟩

def run (s : Frontline F P) := loop (2*s.width+2) s

inductive Progress : Frontline F P → Frontline F P → Prop
  | stop (s : Frontline F P) : Progress s s
  | go {s t u : Frontline F P} (e : s.next = some t) (rest : Progress t u) : Progress s u

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

structure Verified (s : Frontline F P) (z : Answer F P) (sc : Scalars P)
    (A : R → Nat → F) (rs : List R) (xs : List Nat) : Prop where
  ready : z.last.Ready sc A rs xs
  progress : Progress s z.last
  stop : Stopped ready
  scans : 1 ≤ z.scans ∧ z.scans ≤ s.desk.quota+1
  finalSize : z.last.width ≤ s.width + 2*s.desk.quota
  probes : z.queries ≤ z.scans*(s.width + 2*s.desk.quota)

theorem Ready.loopOk (v : s.Ready sc A rs xs) (n : Nat) (more : s.desk.quota < n) :
    Verified s (loop n s) sc A rs xs := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    rw [loop]
    cases e : s.next with
    | none =>
      refine ⟨v,.stop _,v.halt e,?_,?_,?_⟩
      · dsimp only; omega
      · dsimp only; omega
      dsimp only
      rw [Nat.one_mul]
      exact Nat.le_trans s.charge (Nat.le_add_right _ _)
    | some t =>
      obtain ⟨w,drop,size⟩ := v.step e
      have ok := ih w (by omega)
      refine ⟨ok.ready,.go e ok.progress,ok.stop,?_,?_,?_⟩
      · have := ok.scans
        dsimp only
        omega
      · have := ok.finalSize
        dsimp only
        omega
      dsimp only
      have cap : t.width + 2*t.desk.quota ≤ s.width + 2*s.desk.quota := by omega
      have start := Nat.le_trans s.charge (Nat.le_add_right s.width (2*s.desk.quota))
      rw [Nat.add_mul,Nat.one_mul,Nat.add_comm s.spent]
      exact Nat.add_le_add (Nat.le_trans ok.probes (Nat.mul_le_mul_left _ cap)) start

theorem Ready.runs (v : s.Ready sc A rs xs) : Verified s s.run sc A rs xs := by
  have h : s.desk.quota ≤ 2*s.width+1 := s.desk.limit
  exact v.loopOk _ (by omega)

theorem Ready.measured (v : s.Ready sc A rs xs) :
    s.run.scans ≤ 2*s.width+2 ∧ s.run.last.width ≤ 5*s.width+2 ∧
      s.run.queries ≤ (2*s.width+2)*(5*s.width+2) := by
  have ok := v.runs
  have len := ok.scans
  have size := ok.finalSize
  have h : s.desk.quota ≤ 2*s.width+1 := s.desk.limit
  exact ⟨by omega,by omega,Nat.le_trans ok.probes (Nat.mul_le_mul (by omega) (by omega))⟩

theorem Progress.preserves {T : Frontline F P → Prop} (walk : Progress s t)
    (v : s.Ready sc A rs xs) (init : T s)
    (next : ∀ s t, Ready s sc A rs xs → T s → s.next = some t → T t) : T t := by
  induction walk with
  | stop => exact init
  | go e _ ih => exact ih (v.step e).1 (next _ _ v init e)

#print axioms Ready.loopOk
#print axioms Ready.runs
#print axioms Ready.measured
#print axioms Progress.preserves
end ForestLine.Executable.Frontline
