import PortEpochDoorPick
/-! Low-to-high bitmap, although the radix reader consumes high-to-low. -/
namespace PortEpoch.Physical.Reader
open Lean.Grind ParityCode ParityPrice ParityMachine
open PortChart hiding physical
open PortBill (physical)
open PeelArray (Block)
open PortChart.Exit (Harvest)
open ParityBud (ends)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P}
  {i j k r N n A B T R g q p : Nat} {L M : List Nat}

variable {p₀ : P}
namespace Bit


def vector := loop (.le 30 10) (reduce ;;ₚ pulse)
def draw := start ;;ₚ vector

def Test (x : Ctrl F P) (B n : Nat) (L : List Nat) : Prop :=
  ∀ i, i<n → (x.index (B+i)≠0 ↔ i∈L)

theorem below (sc : Scalars P) (n : Nat) (p : P) {i : Nat}
    (mi : i∈labels sc n p) : i<2*n := by
  induction n generalizing p with
  | zero => simp [labels,PortChart.Exit.Slice.reader,ends] at mi
  | succ n ih =>
    rw [labels,PortChart.Exit.Slice.reader] at mi
    by_cases a : tag sc n≤p
    · rw [ite_eq_left a] at mi
      change i∈((2*n)::(2*n+1)::labels sc n _) at mi
      simp only [List.mem_cons] at mi
      rcases mi with e|e|m
      · omega
      · omega
      have := ih _ m;omega
    by_cases b : p≤ -tag sc n
    · rw [ite_eq_right a,ite_eq_left b] at mi
      change i∈((2*n)::(2*n+1)::labels sc n _) at mi
      simp only [List.mem_cons] at mi
      rcases mi with e|e|m
      · omega
      · omega
      have := ih _ m;omega
    rw [ite_eq_right a,ite_eq_right b] at mi
    have := ih _ mi;omega

theorem extend (base : 128≤B) {p : P} {v : Bool}
    (step : Output sc x y (B+2*n) n p₀ p v)
    (w : Along y z B (B+2*n)) (rest : Test z B (2*n) (labels sc n p)) :
    Test z B (2*(n+1)) (labels sc (n+1) p₀) := by
  intro i h
  rw [step.list,List.mem_append]
  by_cases l : i<2*n
  · have non : i∉item n v:=by cases v <;> simp [item] <;> omega
    rw [rest i l,or_iff_right non]
  have off : i∉labels sc n p:=fun m=>l (below _ _ _ m)
  rw [or_iff_left off,w.keep _ (by omega) (by omega)]
  have t : i=2*n ∨ i=2*n+1:=by omega
  rcases t with e|e
  · subst i;rw [step.bit];cases v <;> simp [item]
  subst i;rw [←Nat.add_assoc,step.bit'];cases v <;> simp [item]

theorem vectorRun (u : Input F P) (h : Row sc x n p₀) (lo : 128≤B)
    (zero : x.index 10=0) (next : x.index 23=B+2*n) :
    ∃ y, Runs sc u vector x y (25*n+1) ∧ Along x y B (B+2*n) ∧
      y.index 23=B ∧ Test y B (2*n) (labels sc n p₀) := by
  induction n generalizing x p₀ with
  | zero =>
    have a : test x (.le 30 10):=by rw [test,h.cnt,zero];omega
    exact ⟨_,Runs.stop _ _ a _,Along.diag x B,next,fun i e=>False.elim (by omega)⟩
  | succ n ih =>
    have a : ¬test x (.le 30 10):=by rw [test,h.cnt,zero];omega
    obtain ⟨v,r,d,s⟩:=reduceRun u h (by omega)
    obtain ⟨q,p,b,l,k⟩:=pulseRun (B:=B+2*n) u s (by omega) (by rw [d.endAt,next];simp;omega)
    have m:=same d (B+2*n+2)
    have f:=m.combine k.toAlong (by omega) (by omega)
    have small := f.lock 10 (by omega) (by decide)
    obtain ⟨y,t,w,z,m⟩:=ih k.row (small.trans zero) k.cur
    have g:=f.combine w (by omega) (by omega)
    rw [show B+2*n+2=B+2*(n+1) by omega] at g
    exact ⟨_,(Runs.again a (r.seq l) t).mono (by omega),g,z,extend lo k w m⟩

theorem drawRun (sc : Scalars P) (u : Input F P) (lo : 128≤B)
    (zero : x.index 10=0) (next : x.index 23=B+2*x.index 13) :
    ∃ y, Runs sc u draw x y (35*x.index 13+5) ∧ Along x y B (B+2*x.index 13) ∧
      y.index 23=B ∧ Test y B (2*x.index 13) (labels sc (x.index 13) (x.value 10)) := by
  have row : Row sc (prep x sc (x.index 13)) (x.index 13) (x.value 10) := ⟨rfl,rfl,rfl,rfl⟩
  have f : Along x (prep x sc (x.index 13)) (B+2*x.index 13) (B+2*x.index 13):=by
    refine ⟨⟨rfl,rfl,fun i h=>ite_eq_right (show i≠11 by omega)⟩,?_⟩
    intro i g _
    unfold prep;rw [set_ne _ _ (by omega),set_ne _ _ (by omega)];rfl
  obtain ⟨y,t,h,z,m⟩:=vectorRun u row lo zero next
  exact ⟨_,((startRun sc u x).seq t).mono (by omega),f.combine h (by omega) (by omega),z,m⟩

#print axioms drawRun
end Bit
end PortEpoch.Physical.Reader
