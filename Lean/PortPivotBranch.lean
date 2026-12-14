import PortPivotGoal

/-! PC257–262 terminate rank two on the very same machine. A winning original line emits exactly one pair; a winning padding line returns infeasible. Larger even ranks enter PC263, changing only index register 36. -/
namespace PortPivot
open PortEvent
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable (tail : Program) (sc : Scalars P) {u : Input F P} {x y z : Ctrl F P} {i j : Nat}

variable {a b r s : Nat} {d e : Bid}

open ParitySquare FiveMachine

def branch (tail : Program) : Program :=
  [.lit (.reg 36) 3,                    -- 257
   .le (.reg 36) (.reg 0) 263,
   .le (.reg 1) (.reg 30) 262,
   .emit (.reg 30),
   .yes,
   .no] ++ tail

def body (tail : Program) :=
  loader (priceCode (scanCode (findCode (suffix (branch tail)))))

abbrev machine (u : Input F P) := live (branch tail) sc u

theorem fetchTail {n : Nat} (h : y.pc=257+n) :
    machine tail sc u y = decode sc u y ((branch tail).getD n .abort) := by
  have e : y.pc=192+(65+n) := by omega
  rw [machine,pc (branch tail) sc (n:=65+n) e,Nat.add_comm 65 n]
  rfl

def reply (u : Input F P) (j : Nat) : Answer :=
  if u.g ≤ j then none else some [pair j]

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

omit [Field F] [DecidableEq F] in
theorem reply_exact (hj : j < count u) :
    ParityPenalty.decode u.G (extra u) u.w (penalty u sc) [pair j] = reply u j := by
  unfold ParityPenalty.decode reply
  by_cases h : u.g ≤ j
  · have mem := memberExtra u (i:=j) (by omega) hj
    have m : pair j ∈ u.G ++ extra u := List.mem_append_right _ mem
    have highCost : ¬ price (ParityPenalty.extend (extra u) u.w (penalty u sc)) [pair j] ≤
        ParityPenalty.radius u.G u.w := by
      intro low
      exact ParityPenalty.real_only u.G (extra u) u.w (penalty u sc) (disjoint u) (high u sc)
        [pair j] _ (List.perm_cons_erase m) low _ List.mem_cons_self mem
    rw [ite_eq_left h,ite_eq_right highCost]
  · obtain ⟨same,low⟩ := ParityPenalty.upper u.G (extra u) u.w (penalty u sc) (disjoint u)
      [pair j] (List.singleton_sublist.mpr (memberInput u (by omega)))
    rw [ite_eq_right h,same,ite_eq_left low]

omit [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P] in
theorem enter (s : Next sc u x) :
    machine tail sc u x = .step (idx x 258 36 3) ∧
    machine tail sc u (idx x 258 36 3) =
      .step (if 3 ≤ u.m then idx x 263 36 3 else idx x 259 36 3) := by
  have m : x.index 0 = u.m := s.start.mem.frame.height
  constructor
  · rw [fetchTail tail sc (n:=0) s.pc]
    change Op.step (idx x (x.pc+1) 36 3) = _
    rw [s.pc]
  · rw [fetchTail tail sc (n:=1) (y:=idx x 258 36 3) rfl]
    change Op.step (if 3 ≤ x.index 0 then idx x 263 36 3 else idx x 259 36 3) = _
    rw [m]

omit [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P] in
theorem returnTwo (s : Next sc u x) (rank : u.m=2) :
    ∃ t ≤ 5, Walk (machine tail sc u) x t (reply u (record x).line) := by
  obtain ⟨h1,h2⟩ := enter tail sc s
  rw [ite_eq_right (by omega)] at h2
  have g : x.index 1 = u.g := s.start.mem.frame.width
  have empty : x.result = [] := s.start.mem.frame.empty
  have h3 : machine tail sc u (idx x 259 36 3) = .step
      (if u.g ≤ x.index 30 then idx x 262 36 3 else idx x 260 36 3) := by
    rw [fetchTail tail sc (n:=2) (y:=idx x 259 36 3) rfl]
    change Op.step (if x.index 1 ≤ x.index 30 then idx x 262 36 3 else idx x 260 36 3) = _
    rw [g]
  change ∃ t ≤ 5, Walk (machine tail sc u) x t (reply u (x.index 30))
  by_cases h : u.g ≤ x.index 30
  · rw [ite_eq_left h] at h3
    rw [reply,ite_eq_left h]
    have h4 : machine tail sc u (idx x 262 36 3) = .finish none := by
      rw [fetchTail tail sc (n:=5) (y:=idx x 262 36 3) rfl];rfl
    exact ⟨4,by decide,.step h1 (.step h2 (.step h3 (.finish h4)))⟩
  · rw [ite_eq_right h] at h3
    rw [reply,ite_eq_right h]
    let y := {idx x 261 36 3 with result := [pair (x.index 30)]}
    have h4 : machine tail sc u (idx x 260 36 3) = .step y := by
      rw [fetchTail tail sc (n:=3) (y:=idx x 260 36 3) rfl]
      change (if x.index 30 < u.g then
        Op.step {idx x 261 36 3 with result := pair (x.index 30)::x.result} else .abort) = _
      rw [ite_eq_left (by omega),empty]
    have h5 : machine tail sc u y = .finish (some [pair (x.index 30)]) := by
      rw [fetchTail tail sc (n:=4) (y:=y) rfl];rfl
    exact ⟨5,by decide,.step h1 (.step h2 (.step h3 (.step h4 (.finish h5))))⟩

theorem rankTwoExit (s : Next sc u x) (rank : u.m=2) :
    ∃ t ≤ 5, Walk (machine tail sc u) x t (reply u (record x).line) ∧ u.right (reply u (record x).line) := by
  obtain ⟨t,ht,w⟩ := returnTwo tail sc s rank
  exact ⟨t,ht,w,(reply_exact sc s.first.optimal.offer.line) ▸ s.first.two rank⟩

end PortPivot

