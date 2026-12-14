import ParityCode

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
The strict model has executable, nonempty instances. For full row rank
and m = 2g, the only possible parity base is the set of all pairs.
A fixed five-instruction machine emits it in exactly 4g+2 instructions
including the loop termination test and the final yes. No advice,
answer map, certificate, random probe or cost annotation is supplied.
-/
namespace ParitySquare
open Lean.Grind ParityCode ParityMachine
  ParityLayout ParityBud ParityBridge ParityTerminal
variable {σ O F P : Type}

theorem permutation {xs ys : List Nat} (hd : xs.Nodup) (sub : xs ⊆ ys)
    (eq : xs.length = ys.length) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    have hz : ys = [] := List.length_eq_zero_iff.mp eq.symm
    rw [hz]
  | cons x xs ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hd
    have hp := List.perm_cons_erase (sub List.mem_cons_self)
    have len := eq.trans hp.length_eq
    rw [List.length_cons,List.length_cons] at len
    have take : xs ⊆ ys.erase x := by
      intro a ha
      have ne : a ≠ x := fun h => hn (h ▸ ha)
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem x ha))
    exact ((ih hd take (Nat.succ.inj len)).cons x).trans hp.symm

variable [Field F]
theorem whole {u : Input F P} (legal : u.Legal) (sq : u.m = u.n) :
    Basis u.a u.rows (ends u.G) := by
  obtain ⟨xs,hsub,hb⟩ := legal.2.2
  apply basis_perm _ _ hb
  apply permutation hb.2.1 hsub
  rw [hb.1,ends_len]
  simpa only [Input.G,Input.rows,Input.n,List.length_map,List.length_range] using sq

theorem optimal [IntModule P] [LE P] [Std.IsLinearOrder P]
    {u : Input F P} (legal : u.Legal) (sq : u.m = u.n) :
    u.right (some u.G) := by
  have h := whole legal sq
  refine ⟨⟨[],by simp⟩,h,?_⟩
  intro use hb
  have len := hb.1.trans h.1.symm
  rw [ends_len,ends_len] at len
  have he : u.G.filter use = u.G := List.filter_sublist.eq_of_length (by omega)
  rw [he]
  exact Std.le_refl _

/-- Subset of the interpreter consisting of pure scalar steps and a
single finish. The step equality is against the actual instruction. -/
inductive Walk (c : σ → Op σ F O) : σ → Nat → O → Prop
  | finish {x o} : c x = .finish o → Walk c x 1 o
  | step {x y t o} : c x = .step y → Walk c y t o → Walk c x (t+1) o


variable [DecidableEq F]
/-- Counter in register 1 is initialized to g. Register 2 is always 0. -/
def program : Program :=
  [.le (.reg 1) (.reg 2) 4,
   .dec (.reg 1) (.reg 1),
   .emit (.reg 1),
   .jump 0,
   .yes]

variable [IntModule P] [LE P] [DecidableLE P] (sc : Scalars P) (u : Input F P)

def state (x : Ctrl F P) (i : Nat) (result : Pairs Nat) : Ctrl F P :=
  { x with pc := i, result := result }

def lower (x : Ctrl F P) (k : Nat) : Ctrl F P :=
  { x with pc := 2, index := ParityMachine.put x.index 1 k }

theorem loop (k : Nat) (x : Ctrl F P) (hk : k ≤ u.g)
    (pc : x.pc = 0) (counter : x.index 1 = k) (z : x.index 2 = 0) :
    Walk (code program sc u) x (4*k+2)
      (some ((List.range k).map pair ++ x.result)) := by
  induction k generalizing x with
  | zero =>
    apply Walk.step (y:=state x 4 x.result)
    · simp [code,program,pc,List.getD,decode,Adr.atReg,z,counter,state]
    · apply Walk.finish
      simp [code,program,state,List.getD,decode]
  | succ k ih =>
    let x₁ := state x 1 x.result
    let x₂ := lower x k
    let x₃ := state x₂ 3 (pair k :: x.result)
    let x₄ := state x₂ 0 (pair k :: x.result)
    have a : code program sc u x = .step x₁ := by
      simp [code,program,pc,List.getD,decode,Adr.atReg,z,counter,x₁,state]
    have b : code program sc u x₁ = .step x₂ := by
      simp [code,program,x₁,x₂,state,lower,List.getD,decode,Adr.atReg,counter]
    have e : code program sc u x₂ = .step x₃ := by
      simp [code,program,x₂,x₃,state,lower,List.getD,decode,Adr.atReg,ParityMachine.put,
        show k < u.g by omega]
    have j : code program sc u x₃ = .step x₄ := by
      simp [code,program,x₃,x₄,state,List.getD,decode]
    have tail := ih x₄ (by omega) rfl (by simp [x₄,x₂,state,lower,ParityMachine.put])
      (by simp [x₄,x₂,state,lower,ParityMachine.put,z])
    rw [List.range_succ,List.map_append,List.append_assoc]
    rw [show 4*(k+1)+2 = 4*k+2+1+1+1+1 by omega]
    exact .step a (.step b (.step e (.step j tail)))

theorem emits : Walk (code program sc u) u.start (4*u.g+2) (some u.G) := by
  have h := loop sc u u.g u.start (Nat.le_refl _) rfl rfl rfl
  simpa only [Input.start,List.append_nil,Input.G] using h

#print axioms permutation
#print axioms whole
#print axioms optimal
#print axioms loop
#print axioms emits
end ParitySquare
