import WordBootWeightFinish

/-! Four real instructions clear the weight cursor and initialize the
three signed accumulator words used by the subsequent ROM loop. -/
namespace WordBootWeightInit
open WordRAM WordRAM.Native WordRAM.Ordinary ParityCode
open WordBootAuxCPU (atPC)
open WordBootGate (save sameEnv ownEnv)
open WordBootCursor (write write_read write_other)

def code : List Code := [.ordinary (.lit (.reg 2) 0),.lit .scale (-1),.lit .outer 1,.lit .hit 0]

def setup (H : File b) := save (save (save H .scale (-1)) .outer 1) .hit 0

variable {b f : Nat} {F : Type} [Lean.Grind.Field F] [DecidableEq F]
    {C : Codec F f} {I : InputROM b f} {σ : State b f} {H : File b}

theorem litAt {pr : List Code} {pc : Nat} {dst : Reg} {z : Int} (room : Small b pc)
    (entry : pr.getD pc (.ordinary .abort) = .lit dst z) (fit : Fits b z) :
    Tick C I pr (atPC σ H pc) (.step (atPC σ (save H dst z) (pc+1))) 1 := by
  unfold Tick Native.fetch atPC
  change Do C I (go σ pc) H (pr.getD (idx b pc).val _) _ _
  rw [idx_eq room,entry]
  have e : onward (go σ pc) (save H dst z) = .step (atPC σ (save H dst z) (pc+1)) := by
    simp only [onward,next,go,atPC,idx_eq room]
  change Do C I (go σ pc) H (.lit dst z) (.step (atPC σ (save H dst z) (pc+1))) 1
  rw [←e]
  exact .lit _ fit

theorem init (before after : List Code) (room : Small b (before.length+3)) (regs : Small b 2)
    {g : Nat} (top : labelAt σ (.reg 1)=g) (w : Nat→Int) :
    Run C I (before++WordBootWeightInit.code++after) (atPC σ H before.length)
      (.step (atPC (write σ 2 0) (WordBootWeightInit.setup H) (before.length+4))) 4 ∧
      WordBootWeightRun.Ready (write σ 2 0) (WordBootWeightInit.setup H) w g 0 := by
  let p := before.length
  let A := save H .scale (-1)
  let B := save A .outer 1
  let D := save B .hit 0
  let y := write σ 2 0
  have vol : Small b 1 := regs.down (by decide)
  have one : Fits b 1 := by exact vol
  have neg : Fits b (-1) := by exact vol
  have e (i : Nat) (hi : i<4) :=
    WordBootCell.embedded before WordBootWeightInit.code after i hi
  have t0 := WordBootRows.litAt (C:=C) (I:=I) (σ:=σ) (H:=H)
    (r:=2) (z:=0) (room.down (by omega)) (e 0 (by decide))
  have t1 := litAt (C:=C) (I:=I) (σ:=y) (H:=H)
    (room.down (by omega)) (e 1 (by decide)) neg
  have t2 := litAt (C:=C) (I:=I) (σ:=y) (H:=A)
    (room.down (by omega)) (e 2 (by decide)) one
  have t3 := litAt (C:=C) (I:=I) (σ:=y) (H:=B)
    room (e 3 (by decide)) fits_zero
  have row : labelAt y (.reg 1)=g :=
    (write_other σ 0 regs vol (by decide)).trans top
  have next := write_read σ 2 (z:=0) small_zero
  refine ⟨.more t0 (.more t1 (.more t2 (.one t3))),
    ⟨row,next,ownEnv B .hit fits_zero,?_,?_,?_⟩⟩
  · exact (sameEnv B (by decide : Reg.outer ≠ .hit) 0).trans (ownEnv A .outer one)
  · exact (sameEnv B (by decide : Reg.scale ≠ .hit) 0).trans
      ((sameEnv A (by decide : Reg.scale ≠ .outer) 1).trans (ownEnv H .scale neg))
  · omega

#print axioms init
end WordBootWeightInit
