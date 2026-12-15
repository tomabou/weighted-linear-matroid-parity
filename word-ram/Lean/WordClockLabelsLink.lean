import WordClockLabelsNative
import WordClockStripFill
import WordFieldRange
namespace WordRAM.FieldCPU.Repair.Reseat.LabelMap
open Ordinary Native Probe WordAudit.Foreign.Weave ParityCode
set_option maxHeartbeats 900000
set_option maxRecDepth 3000
variable {F:Type} [Lean.Grind.Field F] [DecidableEq F] {b f pc p q stop start line alias d h c m g i k j n z :Nat}
    {C:Codec F f} {I:InputROM b f} {prog pre: List Code} {σ τ υ:State b f} {H:File b}
    {s t y:Slots}

open Strip (Data)
open WordAudit.Clock.Cycle (loc)
variable {xs:List Nat} {names labels heads color J:Nat→Nat} {H₀:File b}

def wall (p n q line len i:Nat):Prop:=p+n≤i ∧ i<q ∧ (i<line ∨ loc line len≤i)

structure Setup (σ:State b f) (p n q d start line:Nat) (xs:List Nat)
    (names labels heads color:Nat→Nat):Prop where
  low:26<p
  sep:p+n≤line
  room:loc line xs.length≤q
  cap:Small b (q+n)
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
    obtain ⟨⟨z,t,side⟩,hit⟩:=g
    exact ⟨⟨by omega,c.down (by omega),side⟩,(h.frame _ (c.down (by omega))
      (by unfold fixed;omega) (.inr z) (.inl t)).trans hit⟩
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
end WordRAM.FieldCPU.Repair.Reseat.LabelMap
