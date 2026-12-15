import WordBootWeightProgram

/-! The physical weight panel is implemented by the same constant program
that loads actual ROM weights and computes the artificial penalty. -/
namespace WordBootWeightFinish
open WordRAM WordRAM.Native WordRAM.Ordinary ParityCode
open WordBootAuxCPU (atPC)
open WordBootGate (save sameEnv)
open WordBootWeightSpec (mass)
open ParityPriceDigits (count)

variable {b f : Nat} {F P : Type} [Lean.Grind.Field F] [DecidableEq F]
  {C : Codec F f} {I : InputROM b f} {σ : State b f} {H : File b} {u : Input F P}

theorem prepare (before after : List Code) (room : Small b (before.length+15))
    {w : Nat → Int} {W : Nat}
    (rank : labelAt σ (.reg 4)=count u) (regs : Small b 4)
    (length : I.data.g.val=u.g) (loaded : ∀ j<u.g, (I.weights (idx b j)).val=w j)
    (bounded : ∀ j<u.g, (w j).natAbs≤W)
    (dim : Small b (count u)) (costRoom : Small b (2*(u.g*W)+1))
    (ready : WordBootWeightRun.Ready σ H w u.g 0) :
    let σ' := WordBootCursor.write σ 2 u.g
    ∃ T fee, Run C I (before++WordBootWeightProgram.code before.length++after) (atPC σ H before.length)
      (.step (atPC σ' T (before.length+16))) fee ∧
      fee≤32*u.g+10*(u.m/2)+26 ∧ WordBootPanel.Main u T w ∧ T.aux=H.aux := by
  let p := before.length
  let A := WordBootWeightRun.code p (p+11)
  let D := WordBootPenalty.code
  let pr := before++WordBootWeightProgram.code p++after
  let y := WordBootCursor.write σ 2 u.g
  have aLen : A.length=11 := rfl
  have sLen : WordBootWeightProgram.setup.length=3 := rfl
  have placement : WordBootWeightRun.Placed pr p (p+11) := by
    simpa only [pr,WordBootWeightProgram.code,List.append_assoc] using WordBootWeightLayout.placed before
      (WordBootWeightProgram.setup++D++after) (p+11)
  have gLe : u.g≤count u := by unfold count; omega
  have roomW : Small b (u.g*W) := costRoom.down (by omega)
  obtain ⟨G,fee,run,charge,out,aux⟩ := WordBootWeightRun.iterate
    (C:=C) (I:=I) placement (room.down (by omega)) (regs.down (by decide))
    length loaded bounded (dim.down gLe) roomW (Nat.zero_le _) ready
  have regG : labelAt y (.reg 1)=u.g := out.top
  have regC : labelAt y (.reg 4)=u.g+u.m/2 := by
    unfold y
    rw [WordBootCursor.write_other σ (a:=2) (j:=4) u.g (regs.down (by decide)) regs (by decide),rank]
    rfl
  have lA : (before++A).length=p+11 := by simp only [List.length_append,aLen,p]
  have prep : Small b ((before++A).length+2) := room.down (by omega)
  let J := save (save (save G .labels u.g) .width (u.g+u.m/2 : Nat)) .width ((u.m/2 : Nat) : Int)
  have work := WordBootWeightProgram.stage (C:=C) (I:=I) (σ:=y) (H:=G)
    (before++A) (D++after) prep regG regC out.neg
  have work' : Run C I pr (atPC y G (p+11)) (.step (atPC y J (p+14))) 13 ∧
    atReg J.env .labels u.g ∧ atReg J.env .width ((u.m/2 : Nat) : Int) ∧ J.main=G.main ∧ J.aux=G.aux ∧
    (J.env .scale).val=(G.env .scale).val ∧
    (J.env .outer).val=(G.env .outer).val ∧ (J.env .hit).val=(G.env .hit).val := by
    simpa only [lA,pr,WordBootWeightProgram.code,List.append_assoc,J,A,D,Nat.add_assoc,show 11+3=14 by decide] using work
  obtain ⟨q,lbl,width,jmain,jaux,scale,one,acc⟩ := work'
  have lD : (before++A++WordBootWeightProgram.setup).length=p+14 := by rw [List.length_append,lA,sLen]
  have placeD : WordBootPenalty.Placed pr (p+14) := by
    have dd := WordBootWeightLayout.penalty (before++A++WordBootWeightProgram.setup) after
    rw [lD] at dd
    refine ⟨?_,?_⟩
    · simpa only [pr,WordBootWeightProgram.code,List.append_assoc,A,D] using dd.1
    · simpa only [pr,WordBootWeightProgram.code,List.append_assoc,A,D] using dd.2
  have mBound : WordBootWeightRun.sum w u.g≤u.g*W :=
    WordBootWeightRun.sum_bound bounded _ (by omega)
  have wm : Small b (2*WordBootWeightRun.sum w u.g+1) := costRoom.down (by omega)
  obtain ⟨T,df,d,dl,fill,da,de⟩ := WordBootPenalty.materialize (C:=C) (I:=I) (H:=J) (σ:=y)
    (m:=u.m/2) placeD room (acc.trans out.mass) (one.trans out.one) lbl width wm dim
  have ts : atReg T.env .scale (-1) := by
    unfold atReg
    rw [de,sameEnv _ (by decide : Reg.scale ≠ .old),scale]
    exact out.neg
  have tOne : atReg T.env .outer 1 := by
    unfold atReg
    rw [de,sameEnv _ (by decide : Reg.outer ≠ .old),one]
    exact out.one
  have filled : WordBootPenalty.filled G.main T.main u.g (u.m/2)
      (2*(mass u w : Int)+1) := by
    rw [←jmain]
    exact fill
  exact ⟨T,fee+(13+df),run.append (q.append d),by omega,
    WordBootPanel.rows out filled dim ts tOne,da.trans (jaux.trans aux)⟩

#print axioms prepare
end WordBootWeightFinish
