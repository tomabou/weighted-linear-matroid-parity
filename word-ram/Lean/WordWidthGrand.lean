import WordWidthInit

/-! Width and block count are recovered from the physical output of the
first-pivot selector. No grand size advice is supplied. -/
namespace WordWidthGrand
open WordRAM WordRAM.Native WordRAM.Ordinary ParityCode
open WordBootAuxCPU (atPC)
open WordBootGate (save sameEnv ownEnv captureAt captured)
open WordAudit (blockWidth blockCount)

def sum : Expr := .add (.reg .labels) (.reg .old)
def start : List Code :=
  [.capture .labels (.reg 0),.capture .old (.reg 4),.compute false .labels sum,
   .lit .width 1,.lit .outer 1,.lit .scale (-1)]
def body (p out : Nat) : List Code :=
  WordWidthSearch.code p (p+4) ++ WordWidthInit.finish ++ WordWidthCount.code (p+6) out
def code (p out : Nat) : List Code := start++body (p+6) out

theorem length (p out : Nat) : (code p out).length=16 := rfl

variable {b f : Nat} {F : Type} [Lean.Grind.Field F] [DecidableEq F]
  {C : Codec F f} {I : InputROM b f} {σ : State b f} {H : File b}

theorem capture (front tail : List Code) (room : Small b (front.length+5))
    {m j : Nat} (mAt : labelAt σ (.reg 0)=m) (jAt : labelAt σ (.reg 4)=j)
    (sumRoom : Small b (m+j)) (oneRoom : Small b 1) :
    ∃ S, Run C I (front++start++tail) (atPC σ H front.length)
        (.step (atPC σ S (front.length+6))) 14 ∧
      WordWidthSearch.Ready S (m+j) 1 ∧ S.main=H.main ∧ S.aux=H.aux := by
  let p := front.length
  let A := save H .labels m
  let B := save A .old j
  let D := save B .labels (m+j : Nat)
  let E := save D .width 1
  let G := save E .outer 1
  let S := save G .scale (-1)
  have mF : Fits b (m:Int) := by simpa only [mAt] using captured σ (.reg 0)
  have jF : Fits b (j:Int) := by simpa only [jAt] using captured σ (.reg 4)
  have one : Fits b 1 := oneRoom
  have neg : Fits b (-1) := oneRoom
  have r (j : Nat) (hj : j<6) := room.down (show p+j≤p+5 by omega)
  have entry (j : Nat) (hj : j<6) := WordBootCell.embedded front start tail j hj
  have t0 := captureAt (C:=C) (I:=I) (σ:=σ) (H:=H) (dst:=.labels) (a:=.reg 0)
    (r 0 (by decide)) (entry 0 (by decide))
  rw [mAt] at t0
  have t1 := captureAt (C:=C) (I:=I) (σ:=σ) (H:=A) (dst:=.old) (a:=.reg 4)
    (r 1 (by decide)) (entry 1 (by decide))
  rw [jAt] at t1
  have sumEv : Eval B.main B.env sum ((m+j : Nat) : Int) 3 := by
    rw [Nat.cast_add]
    exact .add (var_read ((sameEnv A (by decide : Reg.labels ≠ .old) _).trans (ownEnv H .labels mF)))
      (var_read (ownEnv A .old jF)) (by rw [←Nat.cast_add]; exact nat_fits sumRoom)
  have t2 := WordBootWeightAbs.compAt (C:=C) (I:=I) (σ:=σ) (H:=B)
    (r 2 (by decide)) (entry 2 (by decide)) sumEv (nat_fits sumRoom)
  have t3 := WordBootWeightInit.litAt (C:=C) (I:=I) (σ:=σ) (H:=D)
    (r 3 (by decide)) (entry 3 (by decide)) one
  have t4 := WordBootWeightInit.litAt (C:=C) (I:=I) (σ:=σ) (H:=E)
    (r 4 (by decide)) (entry 4 (by decide)) one
  have t5 := WordBootWeightInit.litAt (C:=C) (I:=I) (σ:=σ) (H:=G)
    (r 5 (by decide)) (entry 5 (by decide)) neg
  refine ⟨S,.more t0 (.more t1 (.more t2 (.more t3 (.more t4 (.one t5))))),
    ⟨?_,?_,ownEnv G .scale neg,?_⟩,rfl,rfl⟩
  · exact (sameEnv G (by decide : Reg.labels ≠ .scale) _).trans
      ((sameEnv E (by decide : Reg.labels ≠ .outer) _).trans
        ((sameEnv D (by decide : Reg.labels ≠ .width) _).trans (ownEnv B .labels (nat_fits sumRoom))))
  · exact (sameEnv G (by decide : Reg.width ≠ .scale) _).trans
      ((sameEnv E (by decide : Reg.width ≠ .outer) _).trans (ownEnv D .width one))
  · exact (sameEnv G (by decide : Reg.outer ≠ .scale) _).trans (ownEnv E .outer one)

theorem tune (front tail : List Code) (out : Nat) (room : Small b (front.length+9))
    {n : Nat} (pos : 1≤n) (space : Small b (5*n)) (a : WordWidthSearch.Ready H n 1) :
    ∃ S q, Run C I (front++body front.length out++tail) (atPC σ H front.length)
        (.step (atPC σ S out)) q ∧ q≤42*blockWidth n+6 ∧
      WordWidthCount.Ready S n (blockCount n) ∧ S.main=H.main ∧ S.aux=H.aux := by
  let p := front.length
  let Q := WordWidthSearch.code p (p+4)
  let R := WordWidthInit.finish
  let Z := WordWidthCount.code (p+6) out
  let prog := front++body p out++tail
  have eQ : (front++Q).length=p+4 := by simp only [List.length_append,p]; rfl
  have eR : (front++Q++R).length=p+6 := by rw [List.length_append,eQ]; rfl
  have root := WordAudit.blockDims pos
  obtain ⟨A,t,r0,tt,aw,aj,ak⟩ := WordWidthSearch.run (C:=C) (I:=I) (σ:=σ)
    front (R++Z++tail) (p+4) (room.down (by omega)) pos (by decide : 1≤1) root.1 space a
  have r0' : Run C I prog (atPC σ H p) (.step (atPC σ A (p+4))) t := by
    simpa only [prog,body,Q,R,Z,List.append_assoc] using r0
  obtain ⟨B,r1,bw,bj,bk⟩ := WordWidthInit.setup (C:=C) (I:=I) (σ:=σ) (H:=A) (front++Q) (Z++tail)
    (room.down (by omega)) aw
  have r1' : Run C I prog (atPC σ A (p+4)) (.step (atPC σ B (p+6))) 2 := by
    rw [eQ] at r1
    simpa only [prog,body,Q,R,Z,List.append_assoc,Nat.add_assoc,show 4+2=6 by decide] using r1
  obtain ⟨S,t2,r2,f2,sw,sj,sk⟩ := WordWidthCount.run (C:=C) (I:=I) (σ:=σ) (H:=B)
    (front++Q++R) tail out (by rw [eR]; exact room) pos (Nat.zero_le _) space bw
  have r2' : Run C I prog (atPC σ B (p+6)) (.step (atPC σ S out)) t2 := by
    rw [eR] at r2
    simpa only [prog,body,Q,R,Z,List.append_assoc] using r2
  have c := root.2.1
  exact ⟨S,t+(2+t2),r0'.append (r1'.append r2'),by omega,sw,sj.trans (bj.trans aj),sk.trans (bk.trans ak)⟩

theorem run (front tail : List Code) (out : Nat) (pc : Small b (front.length+15))
    {m j : Nat} (mAt : labelAt σ (.reg 0)=m) (jAt : labelAt σ (.reg 4)=j)
    (pos : 1≤m+j) (space : Small b (5*(m+j))) :
    ∃ S q, Run C I (front++code front.length out++tail)
        (atPC σ H front.length) (.step (atPC σ S out)) q ∧
      q≤42*blockWidth (m+j)+20 ∧ WordWidthCount.Ready S (m+j) (blockCount (m+j)) ∧
      S.main=H.main ∧ S.aux=H.aux := by
  let p := front.length
  let Q := body (p+6) out
  have s : (front++start).length=p+6 := by simp only [List.length_append,p]; rfl
  obtain ⟨A,r0,ready,am,aa⟩ := capture (C:=C) (I:=I) (σ:=σ) (H:=H) front (Q++tail)
    (pc.down (by omega)) mAt jAt (space.down (by omega)) (space.down (by omega))
  obtain ⟨S,t,r1,f1,done,sm,sa⟩ := tune (C:=C) (I:=I) (σ:=σ) (H:=A)
    (front++start) tail out (pc.down (by rw [s])) pos space ready
  have r0' : Run C I (front++code p out++tail) (atPC σ H p) (.step (atPC σ A (p+6))) 14 := by
    simpa only [code,Q,List.append_assoc] using r0
  have r1' : Run C I (front++code p out++tail) (atPC σ A (p+6)) (.step (atPC σ S out)) t := by
    rw [s] at r1
    simpa only [code,List.append_assoc] using r1
  exact ⟨S,14+t,r0'.append r1',by omega,done,sm.trans am,sa.trans aa⟩

#print axioms run
end WordWidthGrand
