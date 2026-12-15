import WordGaugeDirectClock
import WordClockTransientSite
namespace WordAudit.Clock.Agenda.Send
open WordRAM WordRAM.Native WordRAM.FieldCPU
open WordRAM.FieldCPU.Repair.Reseat (At returnPc placeLen recovery)
open WordBootWiredImage (clockStart contactStart meeting hitLength)
open RollKernel (Recipe)
set_option maxRecDepth 12500
set_option maxHeartbeats 850000
variable {k resume halt alt d q dest rise seedPc meter terminal done:Nat}
  {a:Recipe .rect (2*k) (4*k+1)} {ex:Joined.Exits} {init middle through extra back:List Code}

open WordRAM.FieldCPU.Repair.Reseat
open WordRAM.Native.Low32.Salary.Roster.Journal.Meter

theorem campusLen
    (entry:meter=Large.start a.tab (clockStart a ex resume halt init)+33)
    (place:terminal=meter+middle.length)
    (dst:done=Repair.Reseat.returnPc a (terminal+9)+2):
    (campusFront a ex resume halt alt init middle through).length=done+16+through.length:=by
  let x:=clockStart a ex resume halt init
  let h:=init++Campus.badge a.tab x++middle
  have body:clockStart a ex resume halt h=Large.stop a.tab x++middle:=by
    unfold h clockStart
    rw [WordBootWiredImage.computed_append,WordBootWiredImage.computed_append]
    exact congrArg (·++middle) (Campus.wholeBadge a.tab x)
  have pos:terminal=Campus.pad a ex resume halt h:=by
    unfold Campus.pad
    rw [body,List.length_append,Large.stopLen,place,entry]
  let v:=Campus.lead a ex resume halt h
  have len:(clockStart a ex resume halt v).length=terminal+9:=by
    unfold v
    rw [Campus.clockSame a ex resume halt h pos,List.length_append,placeLen]
    exact congrArg (·+9) pos.symm
  let p:=meeting a ex resume halt v
  have r:(recovery p alt).length=16:=rfl
  change (contactStart a ex resume halt p (p+12) v (recovery p alt)++through).length=_
  unfold contactStart
  rw [List.length_append,List.length_append,List.length_append,hitLength,len,r,dst]
  rfl


theorem calendarPos (d q dest rise seedPc alt:Nat) (extra back:List Code)
    (entry:meter=Large.start a.tab (clockStart a ex resume halt init)+33)
    (place:terminal=meter+middle.length)
    (dst:done=Repair.Reseat.returnPc a (terminal+9)+2):
    let through:=Origin.upgrade++(Campus.exit a done++extra)
    let pc:=(campusFront a ex resume halt alt init middle through).length
    let prog:=assembledClock a d ex resume halt alt q dest rise seedPc init middle through back
    pc=done+16+35+551+extra.length ∧
    prog=Campus.mounted a ex resume halt alt (goTail a d q dest) init middle
      (Origin.upgrade++(Campus.exit a done++(extra++block a pc rise seedPc))) back:=by
  intro through pc prog
  constructor
  · have len:(Campus.exit a done).length=551:=WordAudit.Foreign.Weave.span ..
    unfold pc
    rw [campusLen entry place dst,show through=Origin.upgrade++(Campus.exit a done++extra) by rfl,
      List.length_append,List.length_append,len,show Origin.upgrade.length=35 by rfl]
    simp only [Nat.add_assoc]
  · change Campus.mounted a ex resume halt alt (goTail a d q dest) init middle
      (through++block a pc rise seedPc) back=_
    simp only [through,List.append_assoc]

#print axioms calendarPos
end WordAudit.Clock.Agenda.Send
