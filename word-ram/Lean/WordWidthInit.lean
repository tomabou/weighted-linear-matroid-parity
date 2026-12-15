import WordWidthCount
import WordBootWeightInit

namespace WordWidthInit
open WordRAM WordRAM.Native WordRAM.Ordinary ParityCode
open WordBootAuxCPU (atPC)
open WordBootGate (save sameEnv ownEnv captureAt captured)
open WordBootWeightInit (litAt)
open WordAudit (blockWidth blockCount)

def first (ix : Nat) : List Code :=
  [.capture .labels (.reg ix),.lit .width 1,.lit .outer 1,.lit .scale (-1)]
def finish : List Code := [.lit .blocks 0,.lit .seen 0]
def code (p i out : Nat) : List Code :=
  first i ++ WordWidthSearch.code (p+4) (p+8) ++ finish ++ WordWidthCount.code (p+10) out

variable {b f : Nat} {F : Type} [Lean.Grind.Field F] [DecidableEq F]
  {C : Codec F f} {I : InputROM b f} {σ : State b f} {H : File b}

theorem start (front tail : List Code) (ix : Nat) (room : Small b (front.length+3))
    {n : Nat} (nAt : labelAt σ (.reg ix)=n) (one : Small b 1) :
    ∃ S, Run C I (front++first ix++tail) (atPC σ H front.length)
        (.step (atPC σ S (front.length+4))) 6 ∧
      WordWidthSearch.Ready S n 1 ∧ S.main=H.main ∧ S.aux=H.aux := by
  let p := front.length
  let A := save H .labels n
  let B := save A .width 1
  let D := save B .outer 1
  let S := save D .scale (-1)
  have h : Fits b (n:Int) := by simpa only [nAt] using captured σ (.reg ix)
  have pos : Fits b 1 := one
  have neg : Fits b (-1) := one
  have r (j : Nat) (hj : j<4) := room.down (show p+j≤p+3 by omega)
  have entry (j : Nat) (hj : j<4) := WordBootCell.embedded front (first ix) tail j hj
  have t0 := captureAt (C:=C) (I:=I) (σ:=σ) (H:=H) (dst:=.labels) (a:=.reg ix)
    (r 0 (by decide)) (entry 0 (by decide))
  rw [nAt] at t0
  have t1 := litAt (C:=C) (I:=I) (σ:=σ) (H:=A) (r 1 (by decide)) (entry 1 (by decide)) pos
  have t2 := litAt (C:=C) (I:=I) (σ:=σ) (H:=B) (r 2 (by decide)) (entry 2 (by decide)) pos
  have t3 := litAt (C:=C) (I:=I) (σ:=σ) (H:=D) (r 3 (by decide)) (entry 3 (by decide)) neg
  refine ⟨S,.more t0 (.more t1 (.more t2 (.one t3))),⟨?_,?_,ownEnv D .scale neg,?_⟩,rfl,rfl⟩
  · exact (sameEnv D (by decide : Reg.labels ≠ .scale) _).trans
      ((sameEnv B (by decide : Reg.labels ≠ .outer) _).trans
       ((sameEnv A (by decide : Reg.labels ≠ .width) _).trans (ownEnv H .labels h)))
  · exact (sameEnv D (by decide : Reg.width ≠ .scale) _).trans
      ((sameEnv B (by decide : Reg.width ≠ .outer) _).trans (ownEnv A .width pos))
  · exact (sameEnv D (by decide : Reg.outer ≠ .scale) _).trans (ownEnv B .outer pos)

theorem setup (front tail : List Code) (room : Small b (front.length+1))
    {n : Nat} (a : WordWidthSearch.Ready H n (blockWidth n)) :
    ∃ S, Run C I (front++finish++tail) (atPC σ H front.length)
        (.step (atPC σ S (front.length+2))) 2 ∧
      WordWidthCount.Ready S n 0 ∧ S.main=H.main ∧ S.aux=H.aux := by
  let A := save H .blocks 0
  let S := save A .seen 0
  have a0 := litAt (C:=C) (I:=I) (σ:=σ) (H:=H) (room.down (by omega : front.length+0≤front.length+1))
    (WordBootCell.embedded front finish tail 0 (by decide)) fits_zero
  have a1 := litAt (C:=C) (I:=I) (σ:=σ) (H:=A) room
    (WordBootCell.embedded front finish tail 1 (by decide)) fits_zero
  have f (q : Reg) (e : q≠.blocks) (h : q≠.seen) :
    (S.env q).val=(H.env q).val := (sameEnv A h _).trans (sameEnv H e _)
  refine ⟨S,.more a0 (.one a1),⟨⟨?_,?_,?_,?_⟩,?_,?_⟩,rfl,rfl⟩
  · exact (f .labels (by decide) (by decide)).trans a.size
  · exact (f .width (by decide) (by decide)).trans a.wide
  · exact (f .scale (by decide) (by decide)).trans a.neg
  · exact (f .outer (by decide) (by decide)).trans a.one
  · exact (sameEnv A (by decide : Reg.blocks ≠ .seen) 0).trans (ownEnv H .blocks fits_zero)
  · have z : (0*blockWidth n : Nat)=0 := Nat.zero_mul _
    rw [z]
    exact ownEnv A .seen fits_zero

theorem run (front tail : List Code) (ix out : Nat) (room : Small b (front.length+13))
    {n : Nat} (pos : 1≤n) (nAt : labelAt σ (.reg ix)=n)
    (width : Small b (5*n)) :
    ∃ S q, Run C I (front++code front.length ix out++tail) (atPC σ H front.length)
        (.step (atPC σ S out)) q ∧ q≤42*blockWidth n+12 ∧
      WordWidthCount.Ready S n (blockCount n) ∧ S.main=H.main ∧ S.aux=H.aux := by
  let p := front.length
  let P := first ix
  let Q := WordWidthSearch.code (p+4) (p+8)
  let R := finish
  let Z := WordWidthCount.code (p+10) out
  let prog := front++code p ix out++tail
  have eP : (front++P).length=p+4 := by simp only [List.length_append,p]; rfl
  have eQ : (front++P++Q).length=p+8 := by rw [List.length_append,eP]; rfl
  have eR : (front++P++Q++R).length=p+10 := by rw [List.length_append,eQ]; rfl
  have one : Small b 1 := width.down (by omega)
  obtain ⟨S,t0,h0,j0,k0⟩ := start (C:=C) (I:=I) (σ:=σ) (H:=H) front (Q++R++Z++tail) ix
    (room.down (by omega)) nAt one
  have r0 : Run C I prog (atPC σ H p) (.step (atPC σ S (p+4))) 6 := by
    simpa only [prog,code,P,Q,R,Z,List.append_assoc] using t0
  have p1 : Small b ((front++P).length+3) := room.down (by omega)
  have root := WordAudit.blockDims pos
  obtain ⟨A,t,r1,tt,aw,aj,ak⟩ := WordWidthSearch.run (C:=C) (I:=I) (σ:=σ) (H:=S)
    (front++P) (R++Z++tail) (p+8) p1 pos (by decide : 1≤1) root.1 width h0
  have r1' : Run C I prog (atPC σ S (p+4)) (.step (atPC σ A (p+8))) t := by
    rw [eP] at r1
    simpa only [prog,code,P,Q,R,Z,List.append_assoc] using r1
  obtain ⟨B,r2,bw,bj,bk⟩ := setup (C:=C) (I:=I) (σ:=σ) (H:=A) (front++P++Q) (Z++tail)
    (room.down (by omega)) aw
  have r2' : Run C I prog (atPC σ A (p+8)) (.step (atPC σ B (p+10))) 2 := by
    rw [eQ] at r2
    simpa only [prog,code,P,Q,R,Z,List.append_assoc,Nat.add_assoc,show 8+2=10 by decide] using r2
  obtain ⟨S',s,r3,ss,sw,sj,sk⟩ := WordWidthCount.run (C:=C) (I:=I) (σ:=σ) (H:=B)
    (front++P++Q++R) tail out (by rw [eR]; exact room) pos (Nat.zero_le _) width bw
  have r3' : Run C I prog (atPC σ B (p+10)) (.step (atPC σ S' out)) s := by
    rw [eR] at r3
    simpa only [prog,code,P,Q,R,Z,List.append_assoc] using r3
  have r := root.2.1
  exact ⟨S',6+(t+(2+s)),r0.append (r1'.append (r2'.append r3')),by omega,sw,
    sj.trans (bj.trans (aj.trans j0)),sk.trans (bk.trans (ak.trans k0))⟩

#print axioms run
end WordWidthInit
