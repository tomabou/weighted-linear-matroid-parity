import WordClockRestartPlan
import WordClockShift
namespace WordRAM.Native.Pane.Restart
open Ordinary Probe Lean.Grind ParityCode ForestLine.Executable
open PortChart.Exit PortChart.Exit.RoundState.Rotor
open PortBill (physical)
open PortController (grand)
open WordRelative.Source
open WordOrbit.Address (axes initial)
open Low32 Low32.Chrono Low32.Chrono.Tint
open Consult.Track Consult.Track.Flow
open WordBootAuxCPU (atPC)
set_option maxHeartbeats 1100000
set_option maxRecDepth 5600
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {x:Sheet F P} {sc:Scalars P} {u:Input F P} {c:Cursor sc u}
  {D N n b f i j k l pc:Nat} {T:TensorBlocks.Table} {H G J:File b} {h:Mem b}
  {σ τ υ:State b f} {C:Codec F f} {I:InputROM b f} {prog:List Code}
  {X Y:RollCode.Tape F}

open WordAudit.Foreign.Weave
variable {s t z:Slots} {g w d r:Nat}


structure AtRow (s:Slots) (D N j:Nat) : Prop where
  pos : s 10=j
  header : s 11=address D N j
  list : s 12=order D N j
  last : s 13=N+1
  base : s 16=D+14*N
  endAt : s 19=N

structure Values (x:Sheet F P) (s:Slots) (D N j:Nat) : Prop where
  blk : s 17=block x j
  dir : s 18=side x j
  name : s 14=token x N j
  ptr : s 15=key D N (axis x j)

structure Sent (x:Sheet F P) (s:Slots) (D N j:Nat) : Prop where
  blk : s (address D N j)=block x j
  dir : s (address D N j+1)=side x j
  name : s (address D N j+2)=token x N j
  ptr : s (key D N (axis x j))=address D N j
  ord : s (order D N j)=address D N j

def free (i:Nat):Prop:=i<10 ∨ (19<i ∧ i≠22)
def apart (x:Sheet F P) (D N j i:Nat):Prop:=
  (i<address D N j ∨ address D N j+2<i) ∧ i≠key D N (axis x j) ∧ i≠order D N j


def cell (i k:Nat):=emitAt i k ⋈ₛ inc i
def paint := cell 15 11 ⋈ₛ cell 12 11 ⋈ₛ cell 11 17 ⋈ₛ cell 11 18 ⋈ₛ cell 11 14 ⋈ₛ inc 10

theorem publish (s:Slots) (i r:Nat) (w:s i=g) (v:s r=d) (e:g≠i) :
    ∃t,Paint (cell i r) s t 2 ∧ t g=d ∧ t i=g+1 ∧ ∀j,j≠i→j≠g→t j=s j:=by
  let t:=WordAudit.Foreign.Weave.write s g d
  have p:Paint (emitAt i r) s t 1:=by unfold t;rw [←w,←v];exact .act _ _
  have r₀:t i=g:=by simp [t,WordAudit.Foreign.Weave.write,w,Ne.symm e]
  let z:=WordAudit.Foreign.Weave.write t i (t i+1)
  have q:Paint (inc i) t z 1:=.act _ _
  refine ⟨z,p.join q,?_,?_,?_⟩
  · simp [z,WordAudit.Foreign.Weave.write,e,t]
  · simp [z,WordAudit.Foreign.Weave.write,r₀]
  intro j ji jg;simp [z,t,WordAudit.Foreign.Weave.write,ji,jg]
theorem nextAt (s:Slots) (i:Nat):
    ∃t,Paint (inc i) s t 1 ∧ t i=s i+1 ∧ ∀k,k≠i→t k=s k:=
  ⟨_,.act _ _,by simp [WordAudit.Foreign.Weave.action,WordAudit.Foreign.Weave.target,result,WordAudit.Foreign.Weave.write],
    fun _ ne=>by simp [WordAudit.Foreign.Weave.action,WordAudit.Foreign.Weave.target,WordAudit.Foreign.Weave.write,ne]⟩

structure Painted (x:Sheet F P) (s t:Slots) (D N j:Nat):Prop where
  reg:AtRow t D N (j+1)
  sent:Sent x t D N j
  same:∀i,free i→apart x D N j i→t i=s i

theorem paintOK (a:Paper x N h) (m:j<N) (lo:42≤D+11*N) (u:AtRow s D N j) (v:Values x s D N j):
    ∃t,Paint paint s t 11 ∧ Painted x s t D N j:=by
  obtain ⟨v0,v1,v2,v3⟩:=v
  obtain ⟨u0,u1,u2,u3,u4,u5⟩:=u
  have below:=a.under m
  unfold address at u1
  unfold key at v3
  unfold order at u2

  obtain ⟨t1,p1,k1,_,r1⟩:=publish s 15 11 v3 u1 (by omega)
  obtain ⟨t2,p2,k2,L,r2⟩:=publish t1 12 11
    ((r1 12 (by decide) (by omega)).trans u2) ((r1 11 (by decide) (by omega)).trans u1) (by omega)
  obtain ⟨t3,p3,k3,B,r3⟩:=publish t2 11 17 (d:=block x j)
    ((r2 11 (by decide) (by omega)).trans ((r1 11 (by decide) (by omega)).trans u1))
    (by rw [r2 17 (by decide) (by omega),r1 17 (by decide) (by omega)];exact v0) (by omega)
  obtain ⟨t4,p4,k4,Q,r4⟩:=publish t3 11 18 B
    (d:=side x j) (by rw [r3 18 (by decide) (by omega),r2 18 (by decide) (by omega),r1 18 (by decide) (by omega)];exact v1) (by omega)
  obtain ⟨t5,p5,k5,R,r5⟩:=publish t4 11 14 Q
    (d:=token x N j) (by rw [r4 14 (by decide) (by omega),r3 14 (by decide) (by omega),r2 14 (by decide) (by omega),r1 14 (by decide) (by omega)];exact v2) (by omega)
  obtain ⟨t6,p6,J,r6⟩:=nextAt t5 10
  have rest (i:Nat) (a:i≠11) (b:i≠12) (c:i≠15) (d:apart x D N j i):t5 i=s i:=by
    unfold apart address key order at d
    rw [r5 i a (by omega),r4 i a (by omega),r3 i a (by omega),r2 i b (by omega),r1 i c (by omega)]
  have low (i:Nat) (u:i≤19) (a:i≠11) (b:i≠12) (c:i≠15):t5 i=s i:=
    rest i a b c (by unfold apart address key order;omega)
  refine ⟨t6,p1.join (p2.join (p3.join (p4.join (p5.join p6)))),⟨?_,?_,?_,?_,?_,?_⟩,
    ⟨?_,?_,?_,?_,?_⟩,?_⟩
  · rw [J,low 10 (by decide) (by decide) (by decide) (by decide),u0]
  · rw [r6 11 (by decide),R];unfold address;omega
  · rw [r6 12 (by decide),r5 12 (by decide) (by omega),r4 12 (by decide) (by omega),
      r3 12 (by decide) (by omega),L];unfold order;omega
  · rw [r6 13 (by decide),low 13 (by decide) (by decide) (by decide) (by decide),u3]
  · rw [r6 16 (by decide),low 16 (by decide) (by decide) (by decide) (by decide),u4]
  · rw [r6 19 (by decide),low 19 (by decide) (by decide) (by decide) (by decide),u5]
  · let z:=D+11*N+3*j
    unfold address;rw [r6 z (by omega),r5 z (by omega) (by omega),r4 z (by omega) (by omega)];exact k3
  · let z:=D+11*N+3*j+1
    unfold address;rw [r6 z (by omega),r5 z (by omega) (by omega)];exact k4
  · let z:=D+11*N+3*j+1+1
    unfold address;rw [r6 z (by omega)];exact k5
  · let z:=D+14*N+axis x j
    unfold key;rw [r6 z (by omega),r5 z (by omega) (by omega),r4 z (by omega) (by omega),
      r3 z (by omega) (by omega),r2 z (by omega) (by omega)];exact k1
  · let z:=D+15*N+j
    unfold order;rw [r6 z (by omega),r5 z (by omega) (by omega),r4 z (by omega) (by omega),
      r3 z (by omega) (by omega)];exact k2
  intro i fi ai;unfold free at fi
  rw [r6 i (by omega),rest i (by omega) (by omega) (by omega) ai]
#print axioms paintOK

end WordRAM.Native.Pane.Restart

