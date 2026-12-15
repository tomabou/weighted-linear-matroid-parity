import WordClockFocus

namespace WordRAM.FieldCPU
open Ordinary Native ParityCode Lean.Grind ParityRectRun
open Address (price static Bounded)
open RollCode (pack Tape)
set_option maxHeartbeats 2000000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {b f n j k pc : Nat} {sc : Scalars P} {u : Input F P}
  {C : Codec F f} {H : File b} {weights : Ix b→ Word b}
  {x y z : Ctrl F P} {q : List Code} {o : Out b f}
open StencilRelink (Buffer Frame)
open FiveStore (Store Op)
open FiveStoreBudget (tick credit adds forced)
open FiveBill (cells touches)
open RollKernel (Recipe)
open PortBill (physical)
open FiveBound (width)
variable {X Y : Tape F} {N w m D ret : Nat} {S T : FiveStore.Store F} {op : Op F}
  {front back : List Code} {a : Recipe .rect (2*k) (4*k+1)}


namespace Repair
open Native.Consult (Saved)
open Native.Probe (index)
open StencilPort (header)
open WordAudit.Clock.Heap (Touched)

variable {σ τ:State b f} {base len:Nat} {t:TensorBlocks.Table}


open Native.Probe (Lines set setpc nextpc set_index set_ok)
open Native.Consult (Cursor Header)
open WordAudit.Clock.Merge (inside value)
variable {prog:List Code} {goAt done gate i j p z:Nat} {I:InputROM b f} {name:Nat→Nat}
  {line:ForestLine.Executable.Frontline F P}


structure Cell (σ:State b f) (n p:Nat) (line:ForestLine.Executable.Frontline F P)
    (name:Nat→Nat) (i j:Nat) (X:Tape F):Prop where
  lo:27≤p
  hi:Small b (p+4)
  low:27≤index σ (p+4)
  cap:Small b (index σ (p+4)+1)
  left:Header b n (visible X σ) line name i (index σ (index σ (p+4)))
  right:Header b n (visible X σ) line name j (index σ (index σ (p+4)+1))

theorem Cell.nudge (c:Cell σ n p line name i j X) (e:Nudge σ τ):
    Cell τ n p line name i j X := by
  obtain ⟨lo,hi,m,f,l,r⟩:=c
  refine ⟨lo,hi,?_,?_,?_,?_⟩
  · rw [e.keep _ hi (by omega) (by omega)];exact m
  · rw [e.keep _ hi (by omega) (by omega)];exact f
  · rw [e.visibleEq,e.keep (p+4) hi (by omega) (by omega),
      e.keep _ (f.down (by omega)) (by omega) (by omega)];exact l
  rw [e.visibleEq,e.keep (p+4) hi (by omega) (by omega),
    e.keep _ f (by omega) (by omega)];exact r

theorem point (L:Lines b pc (focus done gate) prog) (atPc:σ.pc.val=pc+2)
    (cap:Small b 26) (pos:index σ 4=p+1) (c:Cell σ n p line name i j X) :
    ∃τ, Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) 7 ∧ τ.pc.val=pc+9 ∧
      index τ 4=index σ (index σ (p+4)) ∧ index τ 7=index σ (index σ (p+4)+1) ∧
      Nudge σ τ := by
  have room:Small b (pc+11):=L.cap
  have e:Nudge σ σ:=⟨fun _ _ _ _=>rfl,rfl,rfl⟩
  let s1:=set σ 4 (index σ 4+1)
  have p3:s1.pc.val=pc+3:=setpc atPc (room.down (by omega))
  have fr1:Nudge σ s1:=e.thenSet (cap.down (by decide)) (by decide) _
  let s2:=set s1 4 (index s1 4+1)
  have p4:s2.pc.val=pc+4:=setpc p3 (room.down (by omega))
  have fr2:Nudge σ s2:=fr1.thenSet (cap.down (by decide)) (by decide) _
  let s3:=set s2 4 (index s2 4+1)
  have p5:s3.pc.val=pc+5:=setpc p4 (room.down (by omega))
  have fr3:Nudge σ s3:=fr2.thenSet (cap.down (by decide)) (by decide) _
  let s4:=set s3 4 (labelAt s3 (.ptr 4))
  have p6:s4.pc.val=pc+6:=setpc p5 (room.down (by omega))
  have fr4:Nudge σ s4:=fr3.thenSet (cap.down (by decide)) (by decide) _
  let s5:=set s4 7 (index s4 4+1)
  have p7:s5.pc.val=pc+7:=setpc p6 (room.down (by omega))
  have fr5:Nudge σ s5:=fr4.thenSet (cap.down (by decide)) (by decide) _
  let s6:=set s5 4 (labelAt s5 (.ptr 4))
  have p8:s6.pc.val=pc+8:=setpc p7 (room.down (by omega))
  have fr6:Nudge σ s6:=fr5.thenSet (cap.down (by decide)) (by decide) _
  let s7:=set s6 7 (labelAt s6 (.ptr 7))
  have p9:s7.pc.val=pc+9:=setpc p8 (room.down (by omega))
  have fr7:Nudge σ s7:=fr6.thenSet (cap.down (by decide)) (by decide) _
  have run:Run C I prog ⟨σ,H⟩ (.step ⟨s7,H⟩) 7:=
    .more (L.issue (i:=2) (op:=.inc (.reg 4) (.reg 4)) (τ:=s1) (show 2<11 by decide) atPc rfl rfl) (.more (L.issue (i:=3) (op:=.inc (.reg 4) (.reg 4)) (τ:=s2) (show 3<11 by decide) p3 rfl rfl) (.more (L.issue (i:=4) (op:=.inc (.reg 4) (.reg 4)) (τ:=s3) (show 4<11 by decide) p4 rfl rfl) (.more (L.issue (i:=5) (op:=.mov (.reg 4) (.ptr 4)) (τ:=s4) (show 5<11 by decide) p5 rfl rfl) (.more (L.issue (i:=6) (op:=.inc (.reg 7) (.reg 4)) (τ:=s5) (show 6<11 by decide) p6 rfl rfl) (.more (L.issue (i:=7) (op:=.mov (.reg 4) (.ptr 4)) (τ:=s6) (show 7<11 by decide) p7 rfl rfl) (.one (L.issue (i:=8) (op:=.mov (.reg 7) (.ptr 7)) (τ:=s7) (show 8<11 by decide) p8 rfl rfl)))))))
  have lo:=c.lo;have hi:=c.hi
  have low:=c.low;have v:=c.cap
  have step1:index s1 4=p+2:=by unfold s1;rw [pos,set_ok (hi.down (by omega))]
  have step2:index s2 4=p+3:=by unfold s2;rw [step1,set_ok (hi.down (by omega))]
  have step3:index s3 4=p+4:=by unfold s3;rw [step2,set_ok hi]
  have step4:index s4 4=index σ (p+4):=by
    unfold s4;rw [value,set_ok (inside s3 _),step3,fr3.keep _ hi (by omega) (by omega)]
  have step5:index s5 7=index σ (p+4)+1:=by unfold s5;rw [step4,set_ok v]
  have old:index s5 4=index σ (p+4):=by
    unfold s5;rw [set_index (cap.down (by decide)) (cap.down (by decide)) (by decide),step4]
  have step6:index s6 4=index σ (index σ (p+4)):=by
    unfold s6
    rw [value,set_ok (inside s5 _),old,fr5.keep _ (v.down (by omega)) (by omega) (by omega)]
  have old7:index s6 7=index σ (p+4)+1:=by
    unfold s6;rw [set_index (cap.down (by decide)) (cap.down (by decide)) (by decide),step5]
  refine ⟨s7,run,p9,?_,?_,fr7⟩
  · unfold s7;rw [set_index (cap.down (by decide)) (cap.down (by decide)) (by decide),step6]
  unfold s7
  rw [value,set_ok (inside s6 _),old7,fr6.keep _ v (by omega) (by omega)]

#print axioms point
end Repair
end WordRAM.FieldCPU


