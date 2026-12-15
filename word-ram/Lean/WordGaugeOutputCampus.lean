import WordGaugeDirectClock
import WordGaugeOutputSend
import WordGaugeOutputMounted

namespace WordRAM.Native.Flow
open Ordinary ParityCode ParityRectRun WordRAM.FieldCPU RollKernel
open WordAudit.Clock.Agenda
open WordRAM.FieldCPU.Joined (Exits)
open WordRAM.FieldCPU.Repair.Reseat
open WordBootWiredImage (clockStart hitStart contactStart)
set_option maxRecDepth 13000
set_option maxHeartbeats 2400000
variable {k b:Nat}

theorem Dry.block (a:Recipe .rect (2*k) (4*k+1)) (pc rise seedPc:Nat):
    Dry (Send.block a pc rise seedPc):=by
  unfold Send.block
  exact (Dry.mounted _ _ _ _).cat (byScan rfl)

theorem Piece.campus (a:Recipe .rect (2*k) (4*k+1)) (ex:Exits) (resume halt alt:Nat)
    (init middle through:List Code) (cap:Small b 478) (beginAt:Dry init) (core:Dry middle) (way:Dry through):
    Piece b 0 (Send.campusFront a ex resume halt alt init middle through) (fun i=>i=478):=by
  let x:=clockStart a ex resume halt init
  let v:=Campus.lead a ex resume halt (init++Campus.badge a.tab x++middle)
  have start:Ext WordBootLinked.front x:=by
    have eq:x=clockStart a ex resume halt []++init:=WordBootWiredImage.computed_append a ex resume halt [] init
    rw [eq]
    exact (Ext.cold a ex resume halt).extend beginAt
  have toBadge:Ext x (clockStart a ex resume halt v):=by
    unfold v Campus.lead
    rw [clockStart,WordBootWiredImage.computed_append,WordBootWiredImage.computed_append,
      WordBootWiredImage.computed_append]
    exact (((Ext.refl x).extend (Dry.badge _ _)).extend core).extend (Dry.place _ _ _)
  have h:Ext x (Send.campusFront a ex resume halt alt init middle through):=by
    unfold Send.campusFront contactStart hitStart
    refine Ext.extend (Ext.extend (Ext.extend (Ext.extend toBadge (Dry.clock _ _ _)) ?_) ?_) way <;> exact byScan rfl
  exact (start.trans h).piece (coldArm cap)

variable {F:Type} [Lean.Grind.Field F] [DecidableEq F] {f n:Nat}
  {C:Codec F f} {I:InputROM b f} {y:Machine b f}

theorem campusBlank (a:Recipe .rect (2*k) (4*k+1)) (d:Nat) (ex:Exits)
    (resume halt alt q dest rise seedPc:Nat) (init middle through back:List Code)
    (i:Dry init) (e:Dry middle) (way:Dry through) (z:Dry back) (w:Small b 478):
    let pc:=(Send.campusFront a ex resume halt alt init middle through).length
    let meet:=Send.successAt a pc
    let prog:=Send.assembledClock a d ex resume halt alt q dest rise seedPc init middle through back
    Small b prog.length → Run C I prog (Native.cold C I) (.step y) n →
    y.cpu.pc.val=meet+46 → y.cpu.out=[]:=by
  intro pc meet prog cap run endAt
  let f:=Send.campusFront a ex resume halt alt init middle through
  let head:=f++Send.block a pc rise seedPc
  have pre:Piece b 0 head (fun i=>i=478):=
    ((Ext.refl f).extend (Dry.block _ _ _ _)).piece (Piece.campus a ex resume halt alt init middle through w i e way)
  have eq:head.length=meet:=by
    rw [show head=f++Send.block a pc rise seedPc by rfl,List.length_append]
    exact Send.blockLen a pc rise seedPc
  have image:prog=ContactSeed.Returning.ramp a d
      (Consult.Track.sendBase a.tab (Consult.Track.crossed a.tab head q)) [.ordinary (.jump dest)] back:=
    (Send.onClock a d ex resume halt alt q dest rise seedPc init middle through back).1
  rw [image] at run cap
  rw [←eq] at endAt
  exact sendFrame a d q dest head back pre z cap run
    (Nat.le_trans (Nat.le_add_right ..) endAt.ge)
    (by rw [Consult.Track.crossedLen];exact endAt.le)

#print axioms campusBlank
end WordRAM.Native.Flow
