import WordFieldBootNative
import WordAuditBoot
import WordAuditChamber
namespace WordAudit.Foreign.Weave
open WordRAM WordRAM.Native WordRAM.Ordinary ParityCode Lean.Grind
open WordRAM.FieldCPU.Portal (Holes)
open WordRAM.FieldCPU.Gauss (arena high)
open PortController (grand)
open PortChart (Job)
open StencilPort (header)
open RollCode (Tape)
open FiveIndexCost (depth)
set_option linter.unusedSectionVars false

variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {D:Job F P} {X:Tape F} {tab:TensorBlocks.Table}

def deckSlot (R N:Nat) := R+60*N
def saveAt (R N:Nat) := R+64*N
def cursorAt (R N:Nat) := saveAt R N+8

theorem scale_ok (D:Job F P) : 128≤D.N ∧ 0<grand D.u ∧ 32*grand D.u≤D.N:=by
  have low:=D.positive
  have m:=D.legal.1
  have le:=D.legal.2.1
  unfold Job.N grand ParityPriceDigits.count
  unfold Input.n at le low ⊢
  omega

theorem gap (D:Job F P) (hdr:D.header=header tab) :
    arena tab D+96*D.N≤high D:=by
  have big:96*D.N≤D.N*D.N:=Nat.mul_le_mul_right _ (by have:=(scale_ok D).1;omega)
  change header tab+8+3*D.N+96*D.N≤high D
  unfold high Job.base
  omega

structure Venue (tab:TensorBlocks.Table) (D:Job F P) (X:Tape F) : Prop where
  lo:26<saveAt (arena tab D) D.N
  left:arena tab D+D.N*9≤saveAt (arena tab D) D.N
  highEnd:cursorAt (arena tab D) D.N+800*grand D.u≤X.ix (header tab+1)
  decks:arena tab D+16*D.N≤deckSlot (arena tab D) D.N
  deckEnd:deckSlot (arena tab D) D.N+D.N≤saveAt (arena tab D) D.N
  field:Holes tab D.N (arena tab D) X
    (firstAt (grand D.u) (cursorAt (arena tab D) D.N))
    (nextAt (grand D.u) (cursorAt (arena tab D) D.N))
    (len (grand D.u))

theorem venue (hdr:D.header=header tab) (placed:X.ix (header tab+1)=high D) :
    Venue tab D X:=by
  have edge:=gap D hdr
  obtain ⟨lo,pos,le⟩:=scale_ok D
  obtain ⟨bound,ht⟩:=exact_size pos
  refine ⟨?_,?_,?_,?_,?_,⟨?_,?_,?_,?_⟩⟩ <;>
    simp only [nextAt,firstAt,stopAt,root,cursorAt,saveAt,deckSlot] <;> omega

#print axioms venue
end WordAudit.Foreign.Weave
