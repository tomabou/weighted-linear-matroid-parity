import PortChartSweepPulse

/-! An executable forward search with linearly many complete scans. The three trace indices count actual structural changes, positive clock moves and charged sweep visits, respectively. All post-fold sweeps are computed from the new desk. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 400000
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

namespace Sweeper
open Potential (rank)
variable [Std.IsLinearOrder P] [OrderedAdd P]
variable {xs : List Nat}

open Potential (envelope)
variable [DecidableEq P] [LT P] [Std.LawfulOrderLT P]

def run (sc : Scalars P) : Nat → Frontline F P → Books P → FramePair F P
  | 0,s,w => poll sc s w
  | n+1,s,w =>
    let q := poll sc s w
    match q.1.next with
    | none => q
    | some z => run sc n (mend q.1 z) (q.2.next q.1)

inductive Travel (sc : Scalars P) (u : Input F P) :
    Frontline F P → Books P → Frontline F P → Books P → Nat → Nat → Nat → Prop
  | finish {s z : Frontline F P} {w w' : Books P} {p : Nat}
      (watch : Check sc u s w z w' p) (hit : Contact z) :
      Travel sc u s w z w' 0 p 0
  | proceed {s q y a z : Frontline F P} {w v w' : Books P} {p d k n m : Nat}
      (watch : Check sc u s w q v p) (old : OpenPhase sc u q v) (ok : Clear q)
      (step : q.next=some y) (fix : Repair sc u (v.next q) y a k)
      (rest : Travel sc u a (v.next q) z w' n d m) :
      Travel sc u s w z w' (n+1) (p+d) (k+m)

def Certified (sc : Scalars P) (u : Input F P) (s : Frontline F P) (w : Books P)
    (out : FramePair F P) : Prop :=
  let z := out.1
  ∃ n p k,Travel sc u s w z out.2 n p k ∧
    n ≤ rank s.desk s.mark ∧ p ≤ n+1 ∧ k ≤ n*envelope s ∧ envelope z≤envelope s ∧
    OpenPhase sc u z out.2 ∧ Clear z ∧ Contact z

omit [LT P] [Std.LawfulOrderLT P] in
theorem prepend {a : Frontline F P} {out : FramePair F P} {k p : Nat}
    (watch : Check sc u s w z u₁ p) (old : OpenPhase sc u z u₁) (ok : Clear z)
    (e : z.next=some y) (fix : Repair sc u (u₁.next z) y a k)
    (drop : rank a.desk a.mark < rank z.desk z.mark)
    (small : envelope a ≤ envelope z) (first : k≤envelope z)
    (rest : Certified sc u a (u₁.next z) out) :
    Certified sc u s w out := by
  obtain ⟨m,d,j,path,less,pulses,count,bound,stage,ready,terminal⟩ := rest
  have tail := Nat.le_trans count (Nat.mul_le_mul_left m small)
  have slope : j+k≤(m+1)*envelope z := by
    rw [Nat.succ_mul]
    exact Nat.add_le_add tail first
  have span : envelope z=envelope s := by cases watch <;> rfl
  have eq : rank z.desk z.mark=rank s.desk s.mark := by cases watch <;> rfl
  have one : p≤1 := by cases watch <;> decide
  refine ⟨m+1,p+d,k+j,.proceed watch old ok e fix path,?_,by omega,?_,?_,
    stage,ready,terminal⟩
  · exact Nat.le_trans (Nat.succ_le_succ less) (Nat.le_trans drop (Nat.le_of_eq eq))
  · rw [Nat.add_comm,←span]
    exact slope
  exact Nat.le_trans bound (Nat.le_trans small (Nat.le_of_eq span))

theorem linear (n : Nat) (h : OpenPhase sc u s w) (c : Clear s)
    (fuel : rank s.desk s.mark ≤ n) :
    Certified sc u s w (run sc n s w) := by
  induction n generalizing s w with
  | zero =>
    obtain ⟨p,watch⟩ := verify h
    obtain ⟨old,ok,eq,env,one⟩ := watch.shape h c
    rcases h.click.2 with yes|hit
    · obtain ⟨y,e⟩ := Option.isSome_iff_exists.mp yes
      have bad := (ok.step old e).1
      exact False.elim (Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_eq eq) fuel)
        (Nat.lt_of_le_of_lt (Nat.zero_le _) bad))
    exact ⟨0,p,0,.finish watch hit,Nat.zero_le _,one,Nat.zero_le _,Nat.le_of_eq env,
      old,ok,hit⟩
  | succ n ih =>
    obtain ⟨p,watch⟩ := verify h
    obtain ⟨old,ok,eq,env,one⟩ := watch.shape h c
    rw [run]
    cases e : (poll sc s w).1.next with
    | none =>
      have hit := h.click.2.resolve_left (fun bad=>by rw [e] at bad;contradiction)
      exact ⟨0,p,0,.finish watch hit,Nat.zero_le _,one,Nat.zero_le _,
        Nat.le_of_eq env,old,ok,hit⟩
    | some y =>
      obtain ⟨k,fix,h',c',drop,env',le⟩ := repair old ok e
      have need := Nat.le_of_succ_le_succ (Nat.le_trans drop (Nat.le_trans (Nat.le_of_eq eq) fuel))
      exact prepend watch old ok e fix drop env' le (ih h' c' need)

def solve (sc : Scalars P) (s : Frontline F P) (w : Books P) :=
  run sc (3*s.width) s w

theorem solveOk (h : OpenPhase sc u s w) (c : Clear s) :
    let z := solve sc s w
    ∃ n p k,Travel sc u s w z.1 z.2 n p k ∧
      n≤3*s.width ∧ p≤3*s.width+1 ∧ k≤21*s.width*s.width ∧ z.1.width ≤ 7*s.width ∧
      OpenPhase sc u z.1 z.2 ∧ Clear z.1 ∧ Contact z.1 := by
  have fuel : rank s.desk s.mark ≤ 3*s.width := Potential.rankBound _ _
  obtain ⟨n,p,k,steps,r,t,work,bound,old,ok,hit⟩ := linear _ h c fuel
  have m := Nat.le_trans r fuel
  have room := Potential.total s
  have mul := Nat.le_trans work (Nat.mul_le_mul m room)
  have width : (solve sc s w).1.width ≤ 7*s.width :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans bound room)
  refine ⟨n,p,k,steps,m,by omega,?_,width,old,ok,hit⟩
  rw [←Nat.mul_assoc,Nat.mul_right_comm 3 s.width 7] at mul
  exact mul

theorem fromPhysical {T : TensorBlocks.Table} {program : Cmd} {D : Job F P}
    {x : Ctrl F P} (h : PortWeighted.Started T program D x) :
    let s := PortLaunch.frontline D.u D.sc T x
    let w := initial D.u x
    let z := solve D.sc s w
    ∃ n p k,Travel D.sc D.u s w z.1 z.2 n p k ∧
      n≤3*s.width ∧ p≤3*s.width+1 ∧ k≤21*s.width*s.width ∧ z.1.width ≤ 7*s.width ∧
      OpenPhase D.sc D.u z.1 z.2 ∧ Clear z.1 ∧ Contact z.1 := by
  refine solveOk (OpenPhase.actual h) ?_
  intro i r ok
  exact nomatch ok.2.2

#print axioms linear
#print axioms solveOk
#print axioms fromPhysical
end Sweeper
end Exit
end PortChart
