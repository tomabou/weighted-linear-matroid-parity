import WordFieldContactDeckRun
import WordFieldContactCopyBounds
import WordFieldContactCopyReturn
import WordGaugePaint
namespace WordRAM.FieldCPU.ContactSeed.CardWords
open Lean.Grind WordRAM Native ParityCode
open WordRAM.Native.Low32.Chrono.Tint.Alumni (src Plan Found)
open WordRAM.Native.Low32.Chrono
open PortChart.Exit
open PortChart.Exit.RoundState.Rotor (Cursor)
open WordRelative.Source (Reach contactAt)
open PortBill (physical)
set_option maxHeartbeats 650000
set_option maxRecDepth 8800
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {c : Cursor sc u} {b : Nat} {A B : File b}

theorem selfActual (contact : (src c).Contact sc u) (h : CopyMap.History A.main (src c).ledger (physical u.n))
    (eq : ∀k i,get B.main .gram 7 k i=get A.main .gram 7 k i)
    (prior : WordRAM.Native.Low32.Chrono.Index A.main (physical u.n) (src c).ledger) (plan : Plan B.env c) (found : Found B.main c)
    (table : ∀i<physical u.n,
      get B.main .gram 31 CopyMap.slot i=((src c).ledger.copied (src c).front.desk.vacant i:Int)+1) :
    Actual c B := by
  refine ⟨plan,found,table,CopyMap.copiedFits h,?_⟩
  intro k hk i hi
  have mem : k∈(src c).ledger.cs := (contact.annotation.scan.ports _ hk).mem
  rw [eq,show i+1=WordRAM.Native.Low32.Ingest.dir i from rfl,prior.bits _ mem _ hi]
  cases (src c).ledger.sets k i <;> rfl

#print axioms selfActual
end WordRAM.FieldCPU.ContactSeed.CardWords
