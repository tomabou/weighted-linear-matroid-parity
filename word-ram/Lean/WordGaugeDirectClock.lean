import WordGaugeDirectImage
import WordSpotLast
import WordClockMounted
namespace WordAudit.Clock.Agenda.Send
open WordRAM WordRAM.Native
open WordRAM.FieldCPU
open WordRAM.FieldCPU.Repair.Reseat (At)
open WordBootWiredImage (Tail clockStart contactStart meeting)
open WordRAM.Native.Consult.Track (crossedLen sendSplit sendAt sendBase)
open WordRAM.Native.Bias.Pay.Cycle (headCode)
open RollKernel (Recipe)
set_option maxRecDepth 12500
set_option maxHeartbeats 1900000
variable {k pc rise seedPc : Nat} {a:Recipe .rect (2*k) (4*k+1)} {prog:List Code}

def quietAt (a:Recipe .rect (2*k) (4*k+1)) (pc:Nat):=closedPc a (probePc a.tab pc)
def successAt (a:Recipe .rect (2*k) (4*k+1)) (pc:Nat):=quietAt a pc+4

def block (a:Recipe .rect (2*k) (4*k+1)) (pc rise seedPc:Nat):=
  mounted a pc (successAt a pc) rise ++ (headCode++[.ordinary (.jump seedPc)])

theorem blockLen (a:Recipe .rect (2*k) (4*k+1)) (pc rise seedPc:Nat):
    pc+(block a pc rise seedPc).length=successAt a pc:=by
  unfold block
  rw [List.length_append,←Nat.add_assoc,mountedLen]
  rfl

theorem blockAt (s:At pc (block a pc rise seedPc) prog):
    At pc (mounted a pc (successAt a pc) rise) prog ∧
    At (quietAt a pc) headCode prog ∧
    At (quietAt a pc+3) [.ordinary (.jump seedPc)] prog:=by
  obtain ⟨h,j⟩:=s.split rfl
  rw [mountedLen] at j
  exact ⟨h,j.split (n:=3) rfl⟩

def campusFront (a:Recipe .rect (2*k) (4*k+1)) (ex:Joined.Exits) (resume halt alt:Nat)
    (init middle through:List Code):=
  let f:=clockStart a ex resume halt init
  let v:=Repair.Reseat.Campus.lead a ex resume halt
    (init++Repair.Reseat.Campus.badge a.tab f++middle)
  let d:=meeting a ex resume halt v
  contactStart a ex resume halt d (d+12) v (Repair.Reseat.recovery d alt)++through

def goTail (a:Recipe .rect (2*k) (4*k+1)) (d q dest:Nat):Tail where
  build _ head back:=
    ContactSeed.Returning.ramp a d (sendBase a.tab (Consult.Track.crossed a.tab head q)) [.ordinary (.jump dest)] back
  keeps _ head back:=by
    obtain ⟨s,r⟩:=(sendSplit a d (Consult.Track.crossed a.tab head q) [.ordinary (.jump dest)] back).2
    obtain ⟨t,e⟩:=Gift.Restore.prefixVisit a.tab (Consult.Track.crossed a.tab head q) s
    exact ⟨_,(r.trans (e.trans (List.append_assoc ..))).symm⟩

def assembledClock (a:Recipe .rect (2*k) (4*k+1)) (d:Nat) (ex:Joined.Exits)
    (resume halt alt q dest rise seedPc:Nat) (init middle through back:List Code):=
  let pc:=(campusFront a ex resume halt alt init middle through).length
  Repair.Reseat.Campus.mounted a ex resume halt alt (goTail a d q dest) init middle
    (through++block a pc rise seedPc) back

theorem onClock (a:Recipe .rect (2*k) (4*k+1)) (d:Nat) (ex:Joined.Exits)
    (resume halt alt q dest rise seedPc:Nat) (init middle through back:List Code):
    let f:=campusFront a ex resume halt alt init middle through
    let pc:=f.length
    let head:=f++block a pc rise seedPc
    let front:=Consult.Track.crossed a.tab head q
    let prog:=assembledClock a d ex resume halt alt q dest rise seedPc init middle through back
    prog=ContactSeed.Returning.ramp a d (sendBase a.tab front) [.ordinary (.jump dest)] back ∧
    At pc (mounted a pc (successAt a pc) rise) prog ∧
    At (quietAt a pc) headCode prog ∧
    At (quietAt a pc+3) [.ordinary (.jump seedPc)] prog ∧
    At (successAt a pc) (crossCode a.tab (successAt a pc) q) prog ∧
    front.length=successAt a pc+46 ∧
    (∃suffix,prog=sendAt a.tab front++suffix) ∧ (∃suffix,prog=Gift.Restore.visit a.tab front suffix):=by
  intro f pc head front prog
  have eq:prog=ContactSeed.Returning.ramp a d (sendBase a.tab front) [.ordinary (.jump dest)] back:=by
    let x:=clockStart a ex resume halt init
    let v:=Repair.Reseat.Campus.lead a ex resume halt (init++Repair.Reseat.Campus.badge a.tab x++middle)
    let p:=meeting a ex resume halt v
    have u:contactStart a ex resume halt p (p+12) v
        (Repair.Reseat.recovery p alt++(through++block a pc rise seedPc))=head:=by
      unfold contactStart
      rw [←List.append_assoc,←List.append_assoc]
      rfl
    change (goTail a d q dest).build a.tab (contactStart a ex resume halt p (p+12) v
      (Repair.Reseat.recovery p alt++(through++block a pc rise seedPc))) back=_
    rw [u]
    rfl
  have ep:head.length=successAt a pc:=by
    rw [show head=f++block a pc rise seedPc by rfl,List.length_append]
    exact blockLen a pc rise seedPc
  have e:(∃suffix,prog=sendAt a.tab front++suffix) ∧
      (∃suffix,prog=Gift.Restore.visit a.tab front suffix):=by rw [eq]; exact sendSplit .. 
  obtain ⟨sf,h₀⟩:=e.2
  obtain ⟨tail,h₁⟩:=Gift.Restore.prefixVisit a.tab front sf
  have h:prog=head++(crossCode a.tab head.length q++tail):=(h₀.trans h₁).trans (List.append_assoc ..)
  have s:At pc (block a pc rise seedPc) prog:=
    ⟨f,_,rfl,h.trans (List.append_assoc ..)⟩
  obtain ⟨j,l,t⟩:=blockAt s
  refine ⟨eq,j,l,t,?_,?_,e⟩
  · rw [←ep];exact ⟨head,tail,rfl,h⟩
  · exact (crossedLen ..).trans (congrArg (·+46) ep)

#print axioms onClock
end WordAudit.Clock.Agenda.Send
