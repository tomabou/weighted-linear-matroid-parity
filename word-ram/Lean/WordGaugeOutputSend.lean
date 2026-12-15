import WordGaugeDirectImage
import WordGaugeOutputBoot
import WordGaugeOutputSite

namespace WordRAM.Native.Flow
open Ordinary ParityCode ParityRectRun WordRAM.FieldCPU RollKernel
open WordRAM.Native.Low32.Chrono.Tint
open WordRAM.FieldCPU.Joined (Exits)
open Consult.Track (sendAt sendBase sendBinary crossed crossedLen zone)
open WordAudit.Clock.Agenda
set_option maxRecDepth 14000
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false

variable {F : Type} [Lean.Grind.Field F] [DecidableEq F] {b f q n t p l : Nat}
  {C:Codec F f} {I:InputROM b f} {H:File b} {pr:List Code}
  {x y:Machine b f} {S:Nat→Prop}

theorem Dry.cross (T:TensorBlocks.Table) (p q:Nat):Dry (Send.crossCode T p q):=byScan rfl

theorem Ext.send (T:TensorBlocks.Table) (front:List Code):
    Ext (Gift.Restore.exit T front) (sendBase T front):=by
  unfold sendBase Alumni.Flag.Layout.landed Alumni.Flag.Layout.deposit sendAt
    ContactSeed.rebased Alumni.Flag.afterMark
  refine Ext.card (Ext.extend (Ext.extend (Ext.extend (Ext.extend (Ext.extend
    (Ext.extend (Ext.refl _) ?_) ?_) ?_) (Dry.rebase _ _)) ?_) ?_) _
  all_goals exact byScan rfl

theorem sendTail (a:Recipe .rect (2*l) (4*l+1)) (d dest:Nat)
    (front back:List Code) (stop:Dry back):
    Ext (Gift.Restore.exit a.tab front)
      (ContactSeed.Returning.ramp a d (sendBase a.tab front) [.ordinary (.jump dest)] back):=by
  obtain ⟨h,t,eq,m,v⟩:=rampDry a d (sendBase a.tab front) [.ordinary (.jump dest)] back
  rw [eq]
  exact ((((Ext.send _ _).extend m).extend (byScan rfl)).extend v).extend stop


theorem Ext.weaker {a₀ a₁:List Code} (e:Ext a₀ a₁):a₀.length≤a₁.length:=by
  obtain ⟨m,rfl,_⟩:=e
  rw [List.length_append]
  exact Nat.le_add_right ..

theorem endSafe (T:TensorBlocks.Table) (head front prog:List Code)
    (pre:Piece b 0 head S) (mid:Ext head front) (post:Ext (Gift.Restore.exit T front) prog)
    (cap:Small b prog.length) (run:Run C I prog x (.step y) n)
    (lo:head.length≤y.cpu.pc.val) (hi:y.cpu.pc.val≤front.length):y.cpu.out=x.cpu.out:=by
  have e:=Piece.exit T (mid.piece pre) (cap.down post.weaker)
  have v:Ext front (atGate T front):=((Ext.refl front).roll T).approach T _
  apply output (post.piece e).good run
  rintro (h|h)
  · have i:=(pre.domain _ h).2
    rw [Nat.zero_add] at i
    exact Nat.not_lt_of_le lo i
  · have a:=hi.trans v.weaker
    exact Nat.not_le_of_lt (Nat.lt_of_le_of_lt a (Nat.lt_add_of_pos_right (show 0<14 by decide))) h.1

/-- Even if the real execution has already visited the winding and reentry code,
no step reaching the cross or its fallthrough can have emitted an answer. -/
theorem sendFrame (a:Recipe .rect (2*l) (4*l+1)) (d q dest:Nat)
    (head back:List Code) (pre:Piece b 0 head S) (stop:Dry back):
    let front:=crossed a.tab head q
    let prog:=ContactSeed.Returning.ramp a d (sendBase a.tab front) [.ordinary (.jump dest)] back
    Small b prog.length → Run C I prog x (.step y) n →
    head.length≤y.cpu.pc.val → y.cpu.pc.val≤front.length → y.cpu.out=x.cpu.out:=by
  intro front prog cap run lo hi
  exact endSafe a.tab head front prog pre ((Ext.refl head).extend (Dry.cross a.tab head.length q))
    (sendTail a d dest front back stop) cap run lo hi

theorem sendBlank (a:Recipe .rect (2*l) (4*l+1)) (d:Nat) (ex:Exits)
    (resume halt alt q dest:Nat) (init extra back:List Code)
    (i:Dry init) (e:Dry extra) (z:Dry back) (w:Small b 478):
    let head:=zone a ex resume halt alt init extra
    let prog:=sendBinary a d ex resume halt alt q dest init extra back
    Small b prog.length → Run C I prog (Native.cold C I) (.step y) n →
    head.length≤y.cpu.pc.val → y.cpu.pc.val≤head.length+46 → y.cpu.out=[]:=by
  intro head prog cap run lo hi
  have s:=Piece.zone a ex resume halt alt init extra w (i.piece _ _) (e.piece _ _)
  exact sendFrame a d q dest head back s z cap run lo (by rw [crossedLen]; exact hi)

#print axioms sendFrame
#print axioms sendBlank
end WordRAM.Native.Flow
