import WordBootWeightLayout

/-! Conversion of the exact counted padding size to a signed word.
Actual register 4 comes from the cardinality loop, rather than the ROM. -/
namespace WordBootWeightProgram
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary ParityCode
open WordBootAuxCPU (atPC)
open WordBootGate (captureAt captured save ownEnv sameEnv)

def widthExpr : Expr := .add (.reg .width) (.mul (.reg .scale) (.reg .labels))
def setup : List Code :=
  [.capture .labels (.reg 1),.capture .width (.reg 4),.compute false .width widthExpr]

def code (p : Nat) : List Code :=
  WordBootWeightRun.code p (p+11) ++ setup ++ WordBootPenalty.code

variable {b f : Nat} {F : Type} [Lean.Grind.Field F] [DecidableEq F]
  {C : Codec F f} {I : InputROM b f} {σ : State b f} {H : File b}

theorem stage (before after : List Code) (room : Small b (before.length+2))
    {g pad : Nat} (gR : labelAt σ (.reg 1)=g) (cR : labelAt σ (.reg 4)=g+pad)
    (neg : atReg H.env .scale (-1)) :
    let Z := save (save (save H .labels g) .width (g+pad : Nat)) .width pad
    Run C I (before++setup++after) (atPC σ H before.length)
      (.step (atPC σ Z (before.length+3))) 13 ∧
    atReg Z.env .labels g ∧ atReg Z.env .width pad ∧ Z.main=H.main ∧ Z.aux=H.aux ∧
    (Z.env .scale).val=(H.env .scale).val ∧
    (Z.env .outer).val=(H.env .outer).val ∧
    (Z.env .hit).val=(H.env .hit).val := by
  let X := save H .labels g
  let Y := save X .width (g+pad : Nat)
  let Z := save Y .width pad
  change Run C I (before++setup++after) (atPC σ H before.length)
    (.step (atPC σ Z (before.length+3))) 13 ∧ _
  have gf := captured σ (.reg 1)
  have cf := captured σ (.reg 4)
  rw [gR] at gf
  rw [cR] at cf
  have pf : Fits b (pad : Int) := by
    unfold Fits at *
    simp only [Int.natAbs_natCast] at *
    omega
  have nf : Fits b (- (g : Int)) := by simpa only [Fits,Int.natAbs_neg] using gf
  have A := captureAt (C:=C) (I:=I) (σ:=σ) (H:=H)
    (room.down (by omega)) (WordBootCell.embedded before setup after 0 (by decide))
  rw [gR] at A
  have B := captureAt (C:=C) (I:=I) (σ:=σ) (H:=X)
    (room.down (by omega)) (WordBootCell.embedded before setup after 1 (by decide))
  rw [cR] at B
  have gx : atReg Y.env .labels g :=
    (sameEnv X (by decide : Reg.labels ≠ .width) (g+pad : Nat)).trans
      (ownEnv H .labels gf)
  have wx : atReg Y.env .width (g+pad : Nat) := ownEnv X .width cf
  have sx : atReg Y.env .scale (-1) :=
    (sameEnv X (by decide : Reg.scale ≠ .width) (g+pad : Nat)).trans
      ((sameEnv H (by decide : Reg.scale ≠ .labels) g).trans neg)
  have product : Eval Y.main Y.env (.mul (.reg .scale) (.reg .labels)) (-(g : Int)) 3 := by
    rw [← Int.neg_one_mul]
    exact .mul (var_read sx) (var_read gx) (by simpa only [Int.neg_one_mul] using nf)
  have eval : Eval Y.main Y.env widthExpr (pad : Int) 5 := by
    have v : ((g+pad : Nat) : Int)+ -(g : Int)=(pad : Int) := by omega
    rw [← v]
    exact .add (var_read wx) product (v ▸ pf)
  have D := WordBootWeightAbs.compAt (C:=C) (I:=I) (σ:=σ) (H:=Y) room
    (WordBootCell.embedded before setup after 2 (by decide)) eval pf
  refine ⟨?_,(sameEnv Y (by decide : Reg.labels ≠ .width) pad).trans gx,
    ownEnv Y .width pf,rfl,rfl,?_,?_,?_⟩
  · have r := Run.more A (.more B (.one D))
    exact r
  · simp only [sameEnv _ (by decide : Reg.scale ≠ .width),
      sameEnv _ (by decide : Reg.scale ≠ .labels)]
  · simp only [sameEnv _ (by decide : Reg.outer ≠ .width),
      sameEnv _ (by decide : Reg.outer ≠ .labels)]
  · simp only [sameEnv _ (by decide : Reg.hit ≠ .width),
      sameEnv _ (by decide : Reg.hit ≠ .labels)]

#print axioms stage
end WordBootWeightProgram
