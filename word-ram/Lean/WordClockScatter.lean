import WordClockLabelsNative
import WordClockStripFill
import WordFieldRange
namespace WordRAM.FieldCPU.Repair.Reseat.Scatter
open LabelMap (Shadow fixed save restore publish retire)
open Ordinary Native Probe WordAudit.Foreign.Weave ParityCode
set_option maxHeartbeats 900000
set_option maxRecDepth 3000
variable {F:Type} [Lean.Grind.Field F] [DecidableEq F] {b f pc p q stop start line alias d h c m g i k j n z :Nat}
    {C:Codec F f} {I:InputROM b f} {prog pre: List Code} {σ τ υ:State b f} {H:File b}
    {s t y:Slots}

open Strip (Data)
open WordAudit.Clock.Cycle (loc)
variable {xs:List Nat} {names labels heads color J:Nat→Nat} {H₀:File b}

def wall (p n q line len i:Nat):Prop:=26<i ∧ i<q+3*n ∧ (i<p ∨ p+n≤i) ∧ (i<q ∨ q+n≤i) ∧ (i<line ∨ loc line len≤i)

structure Setup (σ:State b f) (p n q d start line:Nat) (xs:List Nat)
    (names labels heads color:Nat→Nat):Prop where
  low:26<p
  sep:p+n≤line
  room:loc line xs.length≤q
  cap:Small b (q+n)
  top:Small b (q+3*n)
  slot:∀z i,xs[z]?=some i→wall p n q line xs.length (start+z) ∧ index σ (start+z)=labels i
  label:∀i∈xs,∃j<n,labels i=p+j ∧ names i=d+2*j
  name:∀i∈xs,wall p n q line xs.length (names i) ∧ index σ (names i)=heads i
  head:∀i∈xs,wall p n q line xs.length (heads i) ∧ index σ (heads i)=color i
  r13:index σ 13=d
  r20:index σ 20=start+xs.length
  r21:index σ 21=start
  r22:index σ 22=loc line xs.length
  r23:index σ 23=loc line xs.length
  r24:index σ 24=p
  r25:index σ 25=q
  r26:index σ 26=p+n

theorem Setup.data (a:Setup σ p n q d start line xs names labels heads color)
    (h:Shadow σ τ p q d n): Data τ line start xs names labels heads color:=by
  have l:=a.low;have e:=a.sep;have c:=a.cap;have r:=a.room
  have same {i v:Nat} (g:wall p n q line xs.length i ∧ index σ i=v):
      Strip.out b line xs.length i ∧ index τ i=v:=by
    obtain ⟨⟨z,t,ok,ok',side⟩,hit⟩:=g
    exact ⟨⟨by omega,a.top.down (by omega),side⟩,(h.frame _ (a.top.down (by omega))
      (by unfold fixed;omega) ok ok').trans hit⟩
  refine ⟨fun _ _ m=>same (a.slot _ _ m),?_,fun _ m=>same (a.name _ m),fun _ m=>same (a.head _ m)⟩
  intro i hi
  obtain ⟨j,qj,eq,ptr⟩:=a.label _ hi
  rw [eq,ptr]
  unfold loc at r
  exact ⟨⟨by omega,c.down (by omega),.inl (by omega)⟩,h.lookup j qj⟩

def keep (i:Nat):Prop:=i<10 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=21 ∨ 22<i

structure Preserved (σ τ:State b f) (q n line len:Nat):Prop where
  regs:∀i,Small b i→keep i→(i<line ∨ loc line len≤i)→(i<q ∨ q+n≤i)→index τ i=index σ i
  data:τ.data=σ.data
  out:τ.out=σ.out

def fee (n len:Nat) :=13*n+24*len+7

structure Layout (b pc p₁ p₂:Nat) (prog:List Code):Prop where
  src:Lines b pc (emit save pc) prog
  first:p₁=pc+width save
  loop:Lines b p₁ (Strip.code p₁ p₂) prog
  endAt:Lines b p₂ (emit restore p₂) prog

theorem copyArray (a:Setup σ p n q d start line xs names labels heads color)
    (arr:WordAudit.Clock.Cycle.Array τ line xs color J names)
    (same:∀i,Small b i→fixed i→index υ i=if p≤i ∧ i<p+n then index σ i else index τ i):
    WordAudit.Clock.Cycle.Array υ line xs color J names:=by
  refine ⟨arr.lo,arr.hi,?_⟩
  intro z i e
  have l:=a.low;have s:=a.sep;have r:=arr.hi;have f:=(List.getElem?_eq_some_iff.mp e).choose
  have eq (v:Nat) (x:loc line z≤v) (y:v≤loc line z+2):index υ v=index τ v:=by
    unfold loc at x y r
    rw [same _ (r.down (by omega)) (by unfold fixed;omega),ite_eq_right (by omega:¬(p≤v ∧ v<p+n))]
  rw [eq (loc line z) (by omega) (by omega),eq (loc line z+1) (by omega) (by omega),
    eq (loc line z+2) (by omega) (by omega)]
  exact arr.cells _ _ e

#print axioms copyArray
end WordRAM.FieldCPU.Repair.Reseat.Scatter

namespace WordRAM.FieldCPU.Repair.Reseat.Scatter
open LabelMap (Shadow fixed save restore publish retire)
open Ordinary Native Probe WordAudit.Foreign.Weave ParityCode
set_option maxHeartbeats 900000
set_option maxRecDepth 3000
variable {F:Type} [Lean.Grind.Field F] [DecidableEq F] {b f pc p q stop start line alias d h c m g i k j n z :Nat}
    {C:Codec F f} {I:InputROM b f} {prog pre: List Code} {σ τ υ:State b f} {H:File b}
    {s t y:Slots}

open Strip (Data)
open WordAudit.Clock.Cycle (loc)
variable {xs:List Nat} {names labels heads color J:Nat→Nat} {H₀:File b}


variable {p₁ p₂:Nat}

theorem run (a:Setup σ p n q d start line xs names labels heads color)
    (L:Layout b pc p₁ p₂ prog) (pos:σ.pc.val=pc)
    (low:Arena.Low σ z) (lit:Address.static (erase prog)≤z)
    (room:Small b (z+fee n xs.length)):
    ∃υ k J,Run C I prog ⟨σ,H⟩ (.step ⟨υ,H⟩) k ∧ k≤fee n xs.length ∧
      υ.pc.val=p₂+width restore ∧ Preserved σ υ q n line xs.length ∧
      WordAudit.Clock.Cycle.Array υ line xs color J names ∧ WordClockJump.Good xs color J ∧
      Arena.Low υ (z+k):=by
  have l:=a.low;have e:=a.sep;have h:=a.room;have cap:=a.cap
  have eq:p+n≤q:=Nat.le_trans e (Nat.le_trans (Nat.le_add_right _ _) h)
  have src:Capped (index σ) z:=fun i=>low (idx b i)
  obtain ⟨v,c,save,j,atV,sh⟩:=publish (C:=C) (I:=I) (H:=H) L.src pos src
    (room.down (by unfold fee;omega)) l eq cap a.r24 a.r25 a.r26 a.r13
  have saved (i:Nat) (lo:20≤i) (hi:i≤26):index v i=index σ i:=
    sh.frame _ (cap.down (by omega)) (by unfold fixed;omega) (.inl (by omega)) (.inl (by omega))
  have next:Small b p₂:=L.endAt.cap.down (Nat.le_add_right _ _)
  obtain ⟨τ,t,J,burst,endPc,steps,stable,arr,good⟩:=Strip.build (C:=C) (I:=I) (H:=H)
    L.loop next (atV.trans L.first.symm) (a.data sh) (by omega)
    ((saved _ (by decide) (by decide)).trans a.r20) ((saved _ (by decide) (by decide)).trans a.r21)
    ((saved _ (by decide) (by decide)).trans a.r22) ((saved _ (by decide) (by decide)).trans a.r23)
  have full:=save.append burst
  have small:Arena.Low τ (z+(c+t)):=Arena.bound low lit full
  have same (i:Nat) (lo:24≤i) (hi:i≤26):index τ i=index σ i:=
    (stable.1 i (cap.down (by omega)) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (.inl (by omega))).trans
    (saved _ (by omega) hi)
  have archive (i:Nat) (m:i<n):index τ (q+i)=index σ (p+i):=
    (stable.1 _ (cap.down (by omega)) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (.inr (by omega))).trans (sh.stored i m)
  obtain ⟨υ,k,r,fee',finish,keep',data,out⟩:=retire (C:=C) (I:=I) (H:=H) L.endAt endPc
    (z:=z+(c+t)) (fun i=>small (idx b i)) (room.down (by unfold fee;omega)) l eq cap
    ((same _ (by decide) (by decide)).trans a.r24) ((same _ (by decide) (by decide)).trans a.r25)
    ((same _ (by decide) (by decide)).trans a.r26) archive
  refine ⟨υ,_,J,full.append r,by unfold fee;omega,finish,⟨?_,data.trans (stable.2.1.trans sh.data),
    out.trans (stable.2.2.trans sh.out)⟩,copyArray a arr keep',good,Arena.bound low lit (full.append r)⟩
  intro i sm reg gap safe
  unfold keep at reg
  have fixedAt:fixed i:=by unfold fixed;omega
  rw [keep' _ sm fixedAt]
  split
  · rfl
  exact (stable.1 _ sm (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) gap).trans (sh.frame _ sm fixedAt (by omega) safe)

#print axioms run
end WordRAM.FieldCPU.Repair.Reseat.Scatter

