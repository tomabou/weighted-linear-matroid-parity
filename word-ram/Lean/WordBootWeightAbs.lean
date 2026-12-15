import WordBootWeightSpec

/-! Native accumulation of the absolute input weight. Each operand is
a signed bounded word, and no absolute-value oracle is part of Code. -/
namespace WordBootWeightAbs
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary ParityCode
open WordBootAuxCPU (atPC jumpAt)
open WordBootGate (save sameEnv ownEnv)

def code (p : Nat) : List Code :=
  [ .branch (.reg .old) (.reg .outer) (p+3),
    .compute false .seen (.reg .old),
    .ordinary (.jump (p+4)),
    .compute false .seen (.mul (.reg .scale) (.reg .old)),
    .compute false .hit (.add (.reg .hit) (.reg .seen)) ]

structure Placed (pr : List Code) (p : Nat) : Prop where
  point : ∀ j<5, pr.getD (p+j) (.ordinary .abort) = (code p).getD j (.ordinary .abort)

variable {b f : Nat} {F : Type} [Field F] [DecidableEq F]
    {C : Codec F f} {I : InputROM b f} {σ : State b f} {H : File b}
    {pr : List Code} {p : Nat}

theorem compAt {pc fee : Nat} {r : Reg} {e : Expr} {z : Int}
    (room : Small b pc)
    (entry : pr.getD pc (.ordinary .abort) = .compute false r e)
    (v : Eval H.main H.env e z fee) (fit : Fits b z) :
      Tick C I pr (atPC σ H pc) (.step (atPC σ (save H r z) (pc+1))) (fee+2) := by
  unfold Tick Native.fetch atPC
  change Do C I (go σ pc) H (pr.getD (idx b pc).val _) _ _
  rw [idx_eq room,entry]
  have g : onward (go σ pc) {H with env := WordRAM.bind H.env r z} =
      .step ⟨go σ (pc+1),save H r z⟩ := by simp only [onward,next,go,save,idx_eq room]
  rw [←g]
  exact .compute v fit

theorem branchAt {pc yes : Nat} {v : Int}
    (room : Small b pc)
    (entry : pr.getD pc (.ordinary .abort) = .branch (.reg .old) (.reg .outer) yes)
    (old : (H.env .old).val = v) (one : (H.env .outer).val=1) :
    Tick C I pr (atPC σ H pc) (.step (atPC σ H (if v<0 then yes else pc+1))) 6 := by
  have t : Tick C I pr (atPC σ H pc) (chosen (go σ pc) H v 1 yes) 6 := by
    unfold Tick Native.fetch atPC
    change Do C I (go σ pc) H (pr.getD (idx b pc).val _) _ _
    rw [idx_eq room,entry]
    exact .branch (var_read old) (var_read one)
  have eq : chosen (go σ pc) H v 1 yes = .step (atPC σ H (if v<0 then yes else pc+1)) := by
    unfold chosen atPC next go
    rw [idx_eq room]
    by_cases h : v<0 <;> simp [h]
  rw [eq] at t
  exact t

theorem accumulate (h : Placed pr p) (room : Small b (p+4)) {a z : Int}
    (value : (H.env .old).val = z) (start : (H.env .hit).val = a)
    (one : (H.env .outer).val=1) (neg : (H.env .scale).val= -1)
    (fit : Fits b (a+(z.natAbs : Int))) :
    ∃ fee, Run C I pr (atPC σ H p)
      (.step (atPC σ (save (save H .seen (z.natAbs : Int)) .hit (a+(z.natAbs : Int))) (p+5))) fee
      ∧ fee≤16 := by
  have loc (j : Nat) (hj : j≤4) : Small b (p+j) := room.down (by omega)
  have t0 := branchAt (C:=C) (I:=I) (σ:=σ) (H:=H)
    (room.down (show p≤p+4 by omega)) (h.point 0 (by decide)) value one
  have vf : Fits b z := value ▸ (H.env .old).property
  have abs : Fits b (z.natAbs : Int) := by simpa only [Fits,Int.natAbs_natCast] using vf
  let G := save H .seen (z.natAbs : Int)
  have add : Eval G.main G.env (.add (.reg .hit) (.reg .seen)) (a+(z.natAbs : Int)) 3 :=
    .add (var_read (by unfold atReg; rw [sameEnv _ (by decide : Reg.hit ≠ .seen),start]))
      (var_read (ownEnv H .seen abs)) fit
  have t4 := compAt (C:=C) (I:=I) (σ:=σ) (H:=G) room (h.point 4 (by decide)) add fit
  by_cases negative : z<0
  · rw [ite_eq_left negative] at t0
    have mul : Eval H.main H.env (.mul (.reg .scale) (.reg .old)) (z.natAbs : Int) 3 := by
      have e : (-1:Int)*z = (z.natAbs : Int) := by omega
      rw [←e]
      exact .mul (var_read neg) (var_read value) (by rw [e]; exact abs)
    let t3 := compAt (C:=C) (I:=I) (σ:=σ) (H:=H) (loc 3 (by decide))
      (h.point 3 (by decide)) mul abs
    exact ⟨16,.more t0 (.more t3 (.one t4)),by decide⟩
  · rw [ite_eq_right negative] at t0
    have vr : Eval H.main H.env (.reg .old) (z.natAbs : Int) 1 := by
      have e : (z.natAbs : Int)=z := by omega
      rw [e]
      exact var_read value
    have t1 := compAt (C:=C) (I:=I) (σ:=σ) (H:=H) (loc 1 (by decide)) (h.point 1 (by decide)) vr abs
    have t2 := jumpAt (C:=C) (I:=I) (σ:=σ) (H:=G) (loc 2 (by decide)) (h.point 2 (by decide))
    exact ⟨15,.more t0 (.more t1 (.more t2 (.one t4))),by decide⟩

#print axioms accumulate
end WordBootWeightAbs
