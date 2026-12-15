import WordClockPoint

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



open Native.Consult (stepTo restore Display first second names)


structure Prepared (b pc done gate:Nat) (prog:List Code) : Prop where
  seek:Lines b pc (focus done gate) prog
  take:Lines b gate (stepTo gate) prog
  reset:Lines b (gate+11) restore prog
  small:Small b 26
  none:Small b done

theorem call (L:Prepared b pc done gate prog) (atPc:σ.pc.val=pc)
    (pos:index σ 15=base) (hit:index σ base=p+1) (zero:index σ 2=0)
    (eight:index σ 8=0) (parked:Parked C x X t N D n σ)
    (c:Cell σ n p line name i j X) :
    ∃τ d, Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) d ∧ τ.pc.val=gate+16 ∧
      Display C x (visible X σ) τ n ∧ index τ 20=first line name i j ∧
      index τ 21=second line name i j ∧ d≤24 := by
  obtain ⟨a,f,posA,four,fr⟩:=startProbe (C:=C) (I:=I) (H:=H) L.seek atPc pos zero L.none L.small
  rw [hit,ite_eq_right (by omega)] at posA
  obtain ⟨d,load,posD,i4,i7,fs⟩:=point (C:=C) (I:=I) (H:=H) L.seek posA L.small
    (four.trans hit) (c.nudge fr)
  have room:Small b (pc+11):=L.seek.cap
  have low:=L.small
  have ca:=c.nudge fr
  have right:=ca.right
  have left:=ca.left
  rw [fr.visibleEq,←i7] at right
  rw [fr.visibleEq,←i4] at left
  have d8:index d 8=0:=(fs.keep _ (low.down (by decide)) (by decide) (by decide)).trans
    ((fr.keep _ (low.down (by decide)) (by decide) (by decide)).trans eight)
  let b0:=set d 9 (index d 16)
  have p10:b0.pc.val=pc+10:=setpc posD (room.down (by omega))
  have ret:Run C I prog ⟨d,H⟩ (.step ⟨go b0 gate,H⟩) 2:=
    .more (L.seek.issue (i:=9) (op:=.mov (.reg 9) (.reg 16)) (τ:=b0)
      (show 9<11 by decide) posD rfl rfl)
      (.one (L.seek.issue (i:=10) (op:=.jump gate) (τ:=go b0 gate)
      (show 10<11 by decide) p10 rfl rfl))
  have pD:=fs.parked (fr.parked parked low) low
  have sv:Saved C x (visible X d) b0 n 2:=pD.restore (Nat.le_trans (Nat.le_add_right _ _) right.endAt) (by omega) low
  rw [fs.visibleEq,fr.visibleEq] at sv
  let y:=go b0 gate
  have c₀:Cursor C x (visible X σ) y n (index d 4) (index d 7):=by
    refine ⟨⟨sv.fixed,sv.data,sv.out,sv.low,sv.saved⟩,?_,?_,?_⟩
    · exact (set_index (low.down (by decide)) (low.down (by decide)) (by decide)).trans
        ((fs.keep _ (low.down (by decide)) (by decide) (by decide)).trans
          ((fr.keep _ (low.down (by decide)) (by decide) (by decide)).trans zero))
    · exact set_index (low.down (by decide)) (low.down (by decide)) (by decide)
    exact set_index (low.down (by decide)) (low.down (by decide)) (by decide)
  have pcY:y.pc.val=gate:=idx_eq (L.take.cap.down (Nat.le_add_right _ _))
  obtain ⟨η,g,dispatch,bound,safe,posE,n1,n2⟩:=names (I:=I) (H:=H) L.take low c₀ left right pcY
  obtain ⟨τ,run,pT,view,z1,z2⟩:=Native.Consult.back (I:=I) (H:=H) L.reset low safe posE
  exact ⟨τ,_,f.append (load.append (ret.append (dispatch.append run))),pT,view,
    z1.trans n1,z2.trans n2,by omega⟩

#print axioms call
end Repair
end WordRAM.FieldCPU


