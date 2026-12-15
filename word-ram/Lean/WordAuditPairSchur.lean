import StencilShearScalar
import ParityBud

/-! Probe a Schur coefficient without physically retiring any port.
    Two loads, reciprocal and negative factor, and two more loads. The
    sole field scratch outside 0..2 is the current allocation frontier. -/
namespace WordAudit.Schur
open Lean.Grind StencilCode StencilPort StencilRelink StencilShearScalar
open RollCode (Tape setI setF)
open ParityMachine
open TensorBlocks (Table)
open FiveStore (Store)
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
variable {F:Type} [Field F] [DecidableEq F] {x y z : Tape F}
  {s:Store F} {t:Table} {N w D i j d r k a c:Nat}

def pair (t:Table) (a c:Nat):Cmd:=
  block [.mov 20 a,.mov 21 c] ;;ₜ StencilRawRead.cmd t

theorem readPair (b:Buffer t s N w D x) (room:N≤64*w*w)
    (_ka:22≤a) (kc:22≤c) (li:x.ix a=i) (lj:x.ix c=j) (hi:i<N) (hj:j<N):
    ∃ y,Runs (pair t a c) x y (2+StencilRawRead.cost t w) ∧
      Preserve x y ∧ y.mem 1=FiveStore.eval s i j ∧ ∀ l,3≤l→y.mem l=x.mem l:=by
  let z:=after x [.mov 20 a,.mov 21 c]
  have q:Preserve x z:=by
    refine ⟨?_,fun _ _ _=>rfl⟩
    intro k ok
    unfold Saved at ok
    simp [z,after,act,setI,put,show k≠20 by omega,show k≠21 by omega]
  have u:z.ix 20=i:=by simp [z,after,act,setI,put,li]
  have v:z.ix 21=j:=by simp [z,after,act,setI,put,lj,show c≠20 by omega]
  have bz:=q.live b
  obtain ⟨y,e,out,_,_⟩:=StencilRawRead.run bz.directory bz.live room
    (u.symm ▸ hi) (v.symm ▸ hj)
  exact ⟨y,(straight x [.mov 20 a,.mov 21 c]).seq e,
    q.trans ⟨out.fixed,fun _ h _=>out.stable _ h⟩,by rw [out.read,u,v],out.stable⟩

def reserve:Cmd:=.part (.atom .zero) ;;ₜ .part (.atom (.store 2 2))
def mult:Cmd:=.atom (.set 10 1) ;;ₜ .part (.atom (.prod 2 2 10))
def plus:Cmd:=.part (.atom .zero) ;;ₜ .part (.atom (.load 0 2)) ;;ₜ
  .atom (.set 10 1) ;;ₜ .atom (.add 10)

theorem reserved (x:Tape F):
    ∃ y,Runs reserve x y 2 ∧ Preserve x y ∧ y.mem (x.ix 2)=x.mem 2:=by
  refine ⟨_,⟨_,.seq (.part (.atom _ .zero)) (.part (.atom _ (.store 2 2))),Nat.le_refl _⟩,
    ⟨fun _ _=>rfl,?_⟩,?_⟩
  · intro i hi lt
    simp [RollCode.act,setF,put,show i≠x.ix 2 by omega,show i≠0 by omega]
  simp [RollCode.act,setF,put]
  grind

theorem multiplied (x:Tape F):
    ∃ y,Runs mult x y 2 ∧ Preserve x y ∧ y.mem (x.ix 2)=x.mem (x.ix 2)*x.mem 1:=by
  refine ⟨_,⟨_,.seq (.atom _ (.set 10 1)) (.part (.atom _ (.prod 2 2 10))),Nat.le_refl _⟩,
    ⟨?_,?_⟩,?_⟩
  · intro i hi;unfold Saved at hi
    simp [act,RollCode.act,setI,setF,put,show i≠10 by omega]
  · intro i hi lt
    simp [act,RollCode.act,setI,setF,put,show i≠x.ix 2 by omega]
  simp [act,RollCode.act,setI,setF,put]

theorem added (x:Tape F) (low:3≤x.ix 2):
    ∃ y,Runs plus x y 4 ∧ Preserve x y ∧ y.mem 0=x.mem 1+x.mem (x.ix 2):=by
  refine ⟨_,⟨_,.seq (.part (.atom _ .zero)) (.seq (.part (.atom _ (.load 0 2)))
    (.seq (.atom _ (.set 10 1)) (.atom _ (.add 10)))),Nat.le_refl _⟩,⟨?_,?_⟩,?_⟩
  · intro i hi;unfold Saved at hi
    simp [act,RollCode.act,setI,setF,put,show i≠10 by omega]
  · intro i hi _
    simp [act,RollCode.act,setI,setF,put,show i≠0 by omega]
  simp [act,RollCode.act,setI,setF,put,show x.ix 2≠0 by omega]
  grind


def one (t:Table) (a c:Nat):Cmd:=
  (((((((pair t 22 23 ;;ₜ save) ;;ₜ pair t a 23) ;;ₜ divide) ;;ₜ reserve)
       ;;ₜ pair t 22 c) ;;ₜ mult) ;;ₜ pair t a c) ;;ₜ plus

def charge (t:Table) (w:Nat):Nat:=4*StencilRawRead.cost t w+23

theorem computed (b:Buffer t s N w D x) (room:N≤64*w*w)
    (ld:x.ix 22=d) (lr:x.ix 23=r) (hd:d<N) (hr:r<N)
    (nz:FiveStore.eval s d r≠0) (ka:22≤a) (kc:22≤c)
    (li:x.ix a=i) (lj:x.ix c=j) (hi:i<N) (hj:j<N):
    ∃ y,Runs (one t a c) x y (charge t w) ∧ Preserve x y ∧
      y.mem 0=ParityBud.schur (FiveStore.eval s) d r i j:=by
  have pos:=StencilBufferIO.floor t
  have free:=b.live.factors.reserve
  have low:3≤x.ix 2:=by omega
  obtain ⟨A,eA,fA,vA,_⟩:=readPair b room (by decide) (by decide) ld lr hd hr
  have lA:=fA.fixed 2 (by unfold Saved;decide)
  obtain ⟨B,eB,fB,vB⟩:=saveInv (x:=A) (by rw [vA];exact nz) (by omega)
  have tB:=fA.trans fB
  obtain ⟨C,eC,fC,vC,mC⟩:=readPair (tB.live b) room ka (by decide)
    ((tB.fixed _ (Or.inr (.inr ka))).trans li) ((tB.fixed _ (by unfold Saved;decide)).trans lr) hi hr
  have lB:=fB.fixed 2 (by unfold Saved;decide)
  have lC:=fC.fixed 2 (by unfold Saved;decide)
  obtain ⟨D',eD,fD,vD⟩:=ratio C
  obtain ⟨E,eE,fE,vE⟩:=reserved D'
  have tE:=((tB.trans fC).trans fD).trans fE
  obtain ⟨G,eG,fG,vG,mG⟩:=readPair (tE.live b) room (by decide) kc
    ((tE.fixed _ (by unfold Saved;decide)).trans ld) ((tE.fixed _ (Or.inr (.inr kc))).trans lj) hd hj
  obtain ⟨H,eH,fH,vH⟩:=multiplied G
  have tH:=(tE.trans fG).trans fH
  obtain ⟨J,eJ,fJ,vJ,mJ⟩:=readPair (tH.live b) room ka kc
    ((tH.fixed _ (Or.inr (.inr ka))).trans li) ((tH.fixed _ (Or.inr (.inr kc))).trans lj) hi hj
  have tJ:=tH.trans fJ
  have lJ:=fJ.fixed 2 (by unfold Saved;decide)
  have lH:=fH.fixed 2 (by unfold Saved;decide)
  have lG:=fG.fixed 2 (by unfold Saved;decide)
  have lE:=fE.fixed 2 (by unfold Saved;decide)
  have lD:=fD.fixed 2 (by unfold Saved;decide)
  obtain ⟨K,eK,fK,vK⟩:=added J (by omega)
  refine ⟨K,((((((((eA.seq eB).seq eC).seq eD).seq eE).seq eG).seq eH).seq eJ).seq eK).mono
    (by unfold charge;omega),tJ.trans fK,?_⟩
  rw [vK,vJ,lJ,lH,mJ _ (by omega),vH,vG,lG,lE,mG _ (by omega),vE,vD,vC,lC,lB,
    mC _ (by omega),vB,vA,ParityBud.schur,Field.div_eq_mul_inv]
  grind

#print axioms computed
end WordAudit.Schur
