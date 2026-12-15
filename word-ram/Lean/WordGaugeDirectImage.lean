import WordGaugeBitmapDoor
import WordGaugeLayoutComplete
import WordFieldContactDeckImage
import WordSpotCross

namespace WordRAM.Native.Consult.Track
open WordRAM.FieldCPU RollKernel
open WordRAM.FieldCPU.ContactSeed.CardWords (deckFront deckSuffix deckSuffixEq)
open Low32.Chrono.Tint
open WordRAM.FieldCPU.Gift.Restore (visit visitEq)
open WordRAM.FieldCPU.Repair.Reseat (At)
open WordRAM.FieldCPU.Joined (Exits)
open WordAudit.Clock.Agenda
set_option maxHeartbeats 1400000
set_option maxRecDepth 10400

def crossed (T:TensorBlocks.Table) (head:List Code) (q:Nat):=
  head++Send.crossCode T head.length q

theorem crossedLen (T:TensorBlocks.Table) (head:List Code) (q:Nat):
    (crossed T head q).length=head.length+46:=by
  rw [crossed,List.length_append,Send.crossLen]

/-- Definitionally directEnd, so that the image can be checked independently
of the proof of its live execution. -/
def sendAt (T:TensorBlocks.Table) (front:List Code):=
  ContactSeed.rebased T (Alumni.Flag.afterMark T
    (Gift.Restore.exit T front++Alumni.Signals.code T) true)

def sendBase (T:TensorBlocks.Table) (front:List Code):=
  deckFront T (Alumni.Flag.Layout.landed T (sendAt T front))

def sendBinary {l:Nat} (a:Recipe .rect (2*l) (4*l+1)) (d:Nat) (cold:Exits)
    (resume halt alt q dest:Nat) (init extra back:List Code):=
  let head:=zone a cold resume halt alt init extra
  let front:=crossed a.tab head q
  ContactSeed.Returning.ramp a d (sendBase a.tab front) [.ordinary (.jump dest)] back

theorem sendSplit {l:Nat} (a:Recipe .rect (2*l) (4*l+1)) (d:Nat) (front right back:List Code):
    let base:=sendBase a.tab front
    let prog:=ContactSeed.Returning.ramp a d base right back
    (∃suffix,prog=sendAt a.tab front++suffix) ∧
    (∃suffix,prog=visit a.tab front suffix):=by
  intro base prog
  obtain ⟨tail,eq⟩:=(ContactSeed.Returning.rampStart a d base right back).2
  have s:∃suffix,prog=sendAt a.tab front++suffix:=by
    unfold prog
    rw [eq]
    unfold base sendBase
    rw [deckSuffixEq]
    simp only [Alumni.Flag.Layout.landed,Alumni.Flag.Layout.deposit,List.append_assoc]
    exact ⟨_,rfl⟩
  refine ⟨s,?_⟩
  obtain ⟨suffix,eq'⟩:=s
  rw [eq']
  simp only [visitEq,sendAt,ContactSeed.rebased,Alumni.Flag.afterMark,List.append_assoc]
  exact ⟨_,rfl⟩

theorem sendSite {l:Nat} (a:Recipe .rect (2*l) (4*l+1)) (d:Nat) (cold:Exits)
    (resume halt alt q dest:Nat) (init extra back:List Code):
    let head:=zone a cold resume halt alt init extra
    let front:=crossed a.tab head q
    let prog:=sendBinary a d cold resume halt alt q dest init extra back
    At head.length (Send.crossCode a.tab head.length q) prog ∧
    (∃suffix,prog=sendAt a.tab front++suffix) ∧
    (∃suffix,prog=visit a.tab front suffix):=by
  intro head front prog
  have e:=sendSplit a d front [.ordinary (.jump dest)] back
  refine ⟨?_,e⟩
  obtain ⟨suffix,eq⟩:=e.2
  obtain ⟨z,h⟩:=Gift.Restore.prefixVisit a.tab front suffix
  refine ⟨head,z,rfl,?_⟩
  exact eq.trans (h.trans (List.append_assoc ..))

#print axioms sendSite
end WordRAM.Native.Consult.Track
