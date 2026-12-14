import PortController
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
The core leaves a bit vector, not a promised answer, in the field bank.
We test the auxiliary part of that vector ourselves. On the success
branch the only emit instructions use original pair indices, in descending
order, so the resulting list has the order of the input.
-/
namespace PortController
open Lean.Grind ParityCode ParityMachine ParityRectRun ParitySquare
open SinglePortStart ParityPad ParityLayout ParityBud ParityTerminal

set_option maxHeartbeats 1500000
set_option maxRecDepth 3000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable (body : Program) (sc : Scalars P) {u : Input F P} {x : Ctrl F P}

def mark (f : Nat → F) (e : Nat × Nat) := decide (f (e.1/2) ≠ 0)
def kept (f : Nat → F) (k : Nat) :=
  ((List.range k).map pair).filter (mark f)

theorem markAt (f : Nat → F) (j : Nat) : mark f (pair j) = decide (f j ≠ 0) := by
  simp [mark, pair]

theorem keptZero (f : Nat → F) (k : Nat) (h : f k = 0) :
    kept f (k+1) = kept f k := by
  simp [kept, List.range_succ, markAt, h]

theorem keptNonzero (f : Nat → F) (k : Nat) (h : f k ≠ 0) :
    kept f (k+1) = kept f k ++ [pair k] := by
  simp [kept, List.range_succ, markAt, h]

theorem emits (k : Nat) (hk : k ≤ u.g) (pc : x.pc = 26)
    (idx4 : x.index 4 = k) (idx2 : x.index 2 = 0) :
    ∃ t, t ≤ 5*k+2 ∧ Walk (step body sc u) x t (some (kept x.field k ++ x.result)) := by
  induction k generalizing x with
  | zero =>
    have a : step body sc u x = .step (jump x 31) := by
      simp [step, code, program, List.getD, decode, Adr.atReg, pc, idx4, jump]
    have b : step body sc u (jump x 31) = .finish (some x.result) := by
      simp [step, code, program, List.getD, decode, jump]
    exact ⟨2,by decide,.step a (.finish b)⟩
  | succ k ih =>
    let a := jump x 27
    let b := idx a 28 4 k
    have ha : step body sc u x = .step a := by
      simp [step, code, program, List.getD, decode, Adr.atReg, pc, idx4, idx2, a, jump]
    have hb : step body sc u a = .step b := by
      simp [step, code, program, List.getD, decode, Adr.atReg, idx4, a, jump, b, idx]
    by_cases hp : x.field k = 0
    · let c := jump b 26
      have hc : step body sc u b = .step c := by
        simp [step, code, program, List.getD, decode, Adr.atReg, a, b, c, idx, jump,
              ParityMachine.put, hp]
      obtain ⟨t,ht,w⟩ := ih (x:=c) (by omega) rfl rfl idx2
      rw [keptZero _ _ hp]
      exact ⟨t+3,by omega,.step ha (.step hb (.step hc w))⟩
    · let c := jump b 29
      let d := state c 30 (pair k :: x.result)
      let e := jump d 26
      have hc : step body sc u b = .step c := by
        simp [step, code, program, List.getD, decode, Adr.atReg, a, b, c, idx, jump,
              ParityMachine.put, hp]
      have hd : step body sc u c = .step d := by
        simp [step, code, program, List.getD, decode, Adr.atReg, a, b, c, d, idx,
              state, jump, ParityMachine.put, show k < u.g by omega]
      have he : step body sc u d = .step e := by
        simp [step, code, program, List.getD, decode, e, d, state, jump]
      obtain ⟨t,ht,w⟩ := ih (x:=e) (by omega) rfl rfl idx2
      rw [keptNonzero _ _ hp, List.append_assoc]
      exact ⟨t+5,by omega,.step ha (.step hb (.step hc (.step hd (.step he w))))⟩

def checked (f : Nat → F) (g : Nat) : Nat → Bool
  | 0 => true
  | k+1 => if f (g+k) = 0 then checked f g k else false

def answer (u : Input F P) (f : Nat → F) (k : Nat) :=
  if checked f u.g k then some (kept f u.g) else none

theorem scans (k : Nat) (pc : x.pc = 22)
    (idx4 : x.index 4 = u.g+k) (idx2 : x.index 2 = 0)
    (idx1 : x.index 1 = u.g) (empty : x.result = []) :
    ∃ t, t ≤ 3*k+5*u.g+3 ∧ Walk (step body sc u) x t (answer u x.field k) := by
  induction k generalizing x with
  | zero =>
    have a : step body sc u x = .step (jump x 26) := by
      simp [step, code, program, List.getD, decode, Adr.atReg, pc, idx4, idx1, jump]
    obtain ⟨t,ht,w⟩ := emits body sc (x:=jump x 26) (u:=u) u.g (Nat.le_refl _) rfl idx4 idx2
    have w' : Walk (step body sc u) (jump x 26) t (some (kept x.field u.g)) := by
      simpa only [jump,empty,List.append_nil] using w
    exact ⟨t+1,by omega,.step a w'⟩
  | succ k ih =>
    let a := jump x 23
    let b := idx a 24 4 (u.g+k)
    have ha : step body sc u x = .step a := by
      simp [step, code, program, List.getD, decode, Adr.atReg, pc, idx4, idx1, a, jump]
    have hb : step body sc u a = .step b := by
      simp [step, code, program, List.getD, decode, Adr.atReg, idx4, a, jump, b, idx,
            show u.g+(k+1)-1 = u.g+k by omega]
    by_cases hp : x.field (u.g+k) = 0
    · let c := jump b 22
      have hc : step body sc u b = .step c := by
        simp [step, code, program, List.getD, decode, Adr.atReg, a, b, c, idx, jump,
              ParityMachine.put, hp]
      obtain ⟨t,ht,w⟩ := ih (x:=c) rfl rfl idx2 idx1 empty
      unfold answer
      rw [checked, if_pos hp]
      exact ⟨t+3, by omega,.step ha (.step hb (.step hc w))⟩
    · let c := jump b 25
      have hc : step body sc u b = .step c := by
        simp [step, code, program, List.getD, decode, Adr.atReg, a, b, c, idx, jump,
              ParityMachine.put, hp]
      have hd : step body sc u c = .finish none := by
        simp [step, code, program, List.getD, decode, c, jump]
      simp only [answer, checked, if_neg hp, Bool.false_eq_true, ↓reduceIte]
      exact ⟨4,by omega,.step ha (.step hb (.step hc (.finish hd)))⟩

theorem checked_iff (f : Nat → F) (g k : Nat) :
    checked f g k = true ↔ ∀ i < k, f (g+i) = 0 := by
  induction k with
  | zero => simp [checked]
  | succ k ih =>
    rw [checked]
    by_cases h : f (g+k) = 0
    · rw [if_pos h, ih]
      constructor
      · intro hall i hi
        by_cases he : i = k
        · rw [he]; exact h
        · exact hall _ (by omega)
      · exact fun hall i hi => hall i (by omega)
    · rw [if_neg h]
      exact ⟨by intro hf; contradiction, fun hall => (h (hall k (by omega))).elim⟩

def selected (u : Input F P) (f : Nat → F) := (ordinary u).filter (mark f)

omit [IntModule P] [LE P] [DecidableLE P] in
theorem onlyOriginal (f : Nat → F) (pass : checked f u.g (u.m/2) = true) :
    selected u f = u.G.filter (mark f) := by
  have all := (checked_iff _ _ _).mp pass
  have zero : (extra u).filter (mark f) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
    obtain ⟨i,hi,hi'⟩ := List.mem_range'.mp hj
    rw [markAt, hi']
    simp [all i hi]
  rw [selected, ordinary, List.filter_append, zero, List.append_nil]

omit [IntModule P] [LE P] [DecidableLE P] in
theorem noPenalty (f : Nat → F) (ok : ∀ e ∈ selected u f, e ∉ extra u) :
    checked f u.g (u.m/2) = true := by
  apply (checked_iff _ _ _).mpr
  intro i hi
  apply Classical.byContradiction
  intro bad
  have hu : pair (u.g+i) ∈ extra u :=
    List.mem_map.mpr ⟨_,List.mem_range'.mpr ⟨i,hi,by simp⟩,rfl⟩
  have hm : mark f (pair (u.g+i)) = true := by simp [markAt, bad]
  have inB : pair (u.g+i) ∈ selected u f :=
    List.mem_filter.mpr ⟨List.mem_append_right _ hu,hm⟩
  exact ok _ inB hu

/-- The data contract mentions no output answer, output cost, or acceptance bit. -/
structure Exit (sc : Scalars P) (u : Input F P) (x : Ctrl F P) : Prop where
  pc : x.pc = 22
  width : x.index 1 = u.g
  zero : x.index 2 = 0
  count : x.index 4 = u.g + u.m/2
  empty : x.result = []
  certificate : Nonempty (Cert (matrix u) u.rows (ordinary u) (cost u sc)
    (selected u x.field) Nat)

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem selectedDecode {f : Nat → F}
    (optimal : Minimum (matrix u) u.rows (ordinary u) (cost u sc) (selected u f)) :
    ParityPenalty.decode u.G (extra u) u.w (penalty u sc) (selected u f) =
      answer u f (u.m/2) := by
  unfold answer ParityPenalty.decode
  by_cases pass : checked f u.g (u.m/2) = true
  · obtain ⟨same,low⟩ := ParityPenalty.upper u.G (extra u) u.w (penalty u sc)
      (disjoint u) _ (List.filter_sublist (p:=mark f))
    rw [if_pos pass, onlyOriginal _ pass, same, if_pos low]
    rfl
  · obtain ⟨rest,part⟩ := optimal.1
    have notCheap : ¬ price (ParityPenalty.extend (extra u) u.w (penalty u sc))
        (selected u f) ≤ ParityPenalty.radius u.G u.w :=
      fun cheap => pass (noPenalty _ (ParityPenalty.real_only u.G (extra u) u.w
        (penalty u sc) (disjoint u) (high u sc) (selected u f) rest part cheap))
    rw [if_neg pass,if_neg notCheap]

theorem decoded (hx : Exit sc u x) :
    ∃ t a, t ≤ 3*(u.m/2)+5*u.g+3 ∧ Walk (step body sc u) x t a ∧ u.right a := by
  obtain ⟨t,ht,w⟩ := scans body sc (u:=u) (x:=x) _ hx.pc hx.count hx.zero hx.width hx.empty
  obtain ⟨z⟩ := hx.certificate
  have opt := minimum_of_certificate z
  refine ⟨t,_,ht,w,?_⟩
  rw [← selectedDecode sc opt]
  apply ParityPad.original
  rcases ParityPenalty.decoded_minimum _ _ _ _ _ _ _ (disjoint u) (high u sc) opt with
    ⟨hd,h⟩ | ⟨hd,h⟩
  · rw [hd]; exact h
  · rw [hd]; exact h

#print axioms scans
#print axioms selectedDecode
#print axioms decoded
end PortController

