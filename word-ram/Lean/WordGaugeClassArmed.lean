import WordGaugeRelocatedLast
import WordBootWeightInit
import WordNativeEquality

/-! Install the class ABI from the two actual export registers. Incoming
.seen is the row count and .width is the auxiliary vector length. -/
namespace WordRAM.GaugeRelocated
open WordRAM.Native WordRAM.Ordinary Lean.Grind ParityCode
open WordBootAuxCPU (atPC)
open WordBootGate (save ownEnv)
open WordBootWeightInit (litAt)

set_option maxRecDepth 8000
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

def advanceWidth : Expr := .add (.reg .width) Equality.oneExpr
def loading : List Code :=
  [.compute false .labels (.reg .seen),.compute false .old (.reg .width),
   .compute false .width advanceWidth,.lit .blk 20,.lit .ti 21,.lit .seen 22,.lit .hit 23]
def armed : List Code := loading++[.execute false full]

structure Lines (pr : List Code) (p : Nat) : Prop where
  atCode : ∀j<8,pr.getD (p+j) (.ordinary .abort)=armed.getD j (.ordinary .abort)

variable {F : Type} [Lean.Grind.Field F] [DecidableEq F] {b f p m n K : Nat}
  {C : Codec F f} {I : InputROM b f} {σ : State b f} {H : File b} {prog : List Native.Code}
  {v : Nat→Nat→Nat} {W : Nat→Int}

theorem computeAt {pc : Nat} {J : File b} {dst : Reg} {e : Expr} {z : Int} {k : Nat}
    (fit : Small b pc) (atOp : prog.getD pc (.ordinary .abort)=.compute false dst e)
    (ev : Eval J.main J.env e z k) (sz : Fits b z) :
    Tick C I prog (atPC σ J pc) (.step (atPC σ (save J dst z) (pc+1))) (k+2) := by
  unfold Tick fetch atPC
  change Do C I (go σ pc) J (prog.getD (idx b pc).val _) _ _
  rw [idx_eq fit,atOp]
  have eq : next (go σ pc)=go σ (pc+1) := by simp only [next,go,idx_eq fit]
  have u := Do.compute (C:=C) (I:=I) (σ:=go σ pc) (H:=J) (lane:=false) (dst:=dst) ev sz
  simpa only [onward,eq,save] using u

theorem armNative (lay : Lines prog p) (fit : Small b (p+7)) (planes : Small b 23)
    (src : Source H.main m n K v W)
    (m' : atReg H.env .seen m) (n' : atReg H.env .width n) (neg : atReg H.env .scale (-1)) :
    ∃ Y r,Run C I prog (atPC σ H p) (.step (atPC σ Y (p+8))) (17+total m n+1) ∧
      Ranks Y.main m r ∧ FinalFrame H.main Y.main ∧ Y.aux=H.aux ∧
      atReg Y.env .seen 22 ∧ atReg Y.env .scale (-1) ∧
      ∀i<m,∀j<m,r i=r j ↔ (∀d<n,v i d=v j d) ∧ W i=W j := by
  have room (j : Nat) (h:j≤7) : Small b (p+j) := fit.down (by omega)
  have fit0 : Small b p := fit.down (by omega)
  let A:=save H .labels (m:Int)
  let B:=save A .old (n:Int)
  let D:=save B .width (n+1:Int)
  let E:=save D .blk 20
  let J:=save E .ti 21
  let L:=save J .seen 22
  let R:=save L .hit 23
  have t0 := computeAt (C:=C) (I:=I) (σ:=σ) (J:=H) fit0 (lay.atCode 0 (by decide))
    (var_read m') (nat_fits m'.small)
  have nA : atReg A.env .width n := one_saved (j:=.labels) (k:=m) n' (by decide)
  have t1 := computeAt (C:=C) (I:=I) (σ:=σ) (J:=A) (room 1 (by decide))
    (lay.atCode 1 (by decide)) (var_read nA) (nat_fits nA.small)
  have nB : atReg B.env .width n := one_saved (j:=.old) (k:=n) nA (by decide)
  have negB : atReg B.env .scale (-1) := by simpa [B,A,save,bind,atReg] using neg
  have o : Eval B.main B.env Equality.oneExpr 1 3 := by
    exact .mul (var_read negB) (var_read negB) (nat_fits (planes.down (show 1≤23 by decide)))
  have dB : Eval B.main B.env advanceWidth ((n:Int)+1) 5 :=
    .add (var_read nB) o (nat_fits src.fit : Fits b ((n:Int)+1))
  have t2 := computeAt (C:=C) (I:=I) (σ:=σ) (J:=B) (room 2 (by decide))
    (lay.atCode 2 (by decide)) dB (nat_fits src.fit : Fits b ((n:Int)+1))
  have phys (j : Nat) (h:j≤23) : Fits b (j:Int) := nat_fits (planes.down h)
  have t3 := litAt (C:=C) (I:=I) (σ:=σ) (H:=D) (room 3 (by decide)) (lay.atCode 3 (by decide)) (phys 20 (by decide))
  have t4 := litAt (C:=C) (I:=I) (σ:=σ) (H:=E) (room 4 (by decide)) (lay.atCode 4 (by decide)) (phys 21 (by decide))
  have t5 := litAt (C:=C) (I:=I) (σ:=σ) (H:=J) (room 5 (by decide)) (lay.atCode 5 (by decide)) (phys 22 (by decide))
  have t6 := litAt (C:=C) (I:=I) (σ:=σ) (H:=L) (room 6 (by decide)) (lay.atCode 6 (by decide)) (phys 23 (by decide))
  have regLabel : atReg R.env .labels m := by
    simp [R,L,J,E,D,B,A,save,atReg,bind,decode (nat_fits m'.small)]
  have regOld : atReg R.env .old n := by
    simp [R,L,J,E,D,B,A,save,atReg,bind,decode (nat_fits n'.small)]
  have regWidth : atReg R.env .width (n+1) := by
    simp [R,L,J,E,D,B,A,save,atReg,bind]
    exact decode (nat_fits src.fit : Fits b ((n:Int)+1))
  have reg20 : atReg R.env .blk 20 := by
    simp [R,L,J,E,D,save,atReg,bind]
    exact decode (phys 20 (by decide))
  have reg21 : atReg R.env .ti 21 := by
    simp [R,L,J,E,save,atReg,bind]
    exact decode (phys 21 (by decide))
  have reg22 : atReg R.env .seen 22 := by
    simp [R,L,J,save,atReg,bind]
    exact decode (phys 22 (by decide))
  have reg23 : atReg R.env .hit 23 := ownEnv _ _ (phys 23 (by decide))
  have regNeg : atReg R.env .scale (-1) := by simpa [R,L,J,E,D,B,A,save,atReg,bind] using neg
  have fetch7 : fetch prog (go σ (p+7))=.execute false full := by
    rw [fetch,show (go σ (p+7)).pc.val=p+7 from idx_eq fit]
    exact lay.atCode 7 (by decide)
  obtain ⟨Y,r,last,rank,frame,classes⟩:=native (C:=C) (I:=I) (σ:=go σ (p+7)) (H:=R)
    src regLabel regOld regWidth reg20 reg21 reg22 reg23 fetch7
  have path : Run C I prog (atPC σ H p) (.step (atPC σ {R with main:=Y} (p+8)))
      (3+(3+(7+(1+(1+(1+(1+(total m n+1)))))))) := by
    have eq : next (go σ (p+7))=go σ (p+8) := by simp only [next,go,idx_eq fit,Nat.add_assoc]
    rw [eq] at last
    exact .more t0 (.more t1 (.more t2 (.more t3 (.more t4 (.more t5 (.more t6 last))))))
  exact ⟨{R with main:=Y},r,by rw [show 17+total m n+1=3+(3+(7+(1+(1+(1+(1+(total m n+1))))))) by omega];exact path,
    rank,frame,rfl,reg22,regNeg,classes⟩

#print axioms armNative
end WordRAM.GaugeRelocated
