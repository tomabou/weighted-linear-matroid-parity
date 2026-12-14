import PortChartSignedWalk
import PortStripsFireGap

/-! Externally visible ABI: a vetoed tournament head is not probed,
and an empty capped scan returns the signed cap itself. -/
namespace PortChart.Cutoff
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart
open ParityPrice (Lex)
open TensorBlocks (Table)
open StencilPort (header)
open PortWorld (Init Request zone clone series firstHeads reserve reserveFee Hit Link Padded)
open PortRecordBank (Trees)
open PortScanSort (levels)
open PortScanTariff (packet)
open PortLaneProofBill (orient)
open PortLaneProofDeadline (packed)
open PortWorldActual (task value warm config bill)
open PortWorldDeadline (SafeYard checkedOrder)
open PortLaneSceneDeadline (Saved)
open PortGauge.Trim.Yard (vault beforeVault gap fence)
open ForestLine.Executable (Desk)
open PortStrips (Shadow Parked)
open PortSignedCap (contactTime)
open PortClockShift (snapshot snapshotRun)
open PortRefresh (fetchRun fetchCost)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6500
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {x y z : Ctrl F P} {t : Table} {trees : Trees} {D : Job F P} {price : Cmd}
  {prior : Request t price D x} {cap : Option (Lex P)} {u : Input F P} {sc : Scalars P}


def contact (t : Table) (enabled : Bool) := firstHeads ;;ₚ program t enabled

def useCap : List Atom :=
  [.subW (.reg 10) (.reg 16) (.reg 16), .addW (.reg 11) (.reg 17) (.reg 10),
   .addW (.reg 10) (.reg 16) (.reg 10)]

def conclude := block [.lit 104 1] ;;ₚ
  fork (.le 103 104) (block useCap) (snapshot ;;ₚ fetchCost)

def fire (t : Table) (enabled : Bool) :=
  (reserve t ;;ₚ contact t enabled) ;;ₚ conclude

def fireFee (prior : Request t price D x) (p : Option (Lex P)) :=
  reserveFee D + ((8*D.N+7*(FiveScan.reads (PortRefresh.task D.u.n prior.desk p)+1))*packet t D.u.n)+44

structure Decoded (a : Desk F P) (n : Nat) (p : Option (Lex P)) (z : Ctrl F P) : Prop where
  date : ∀d,(FiveScan.run (PortRefresh.task n a p)).time=some d → contactTime z=d
  hit : ∀e,(FiveScan.run (PortRefresh.task n a p)).winner=some e → Hit a n e z

theorem cutoffPrice :
    contactTime (after sc x useCap)=PriceBank.read x (PriceBank.regs 16) := by
  change (⟨x.value 16 + (x.value 16-x.value 16), x.value 17+(x.value 16-x.value 16)⟩ : Lex P)=
    ⟨x.value 16,x.value 17⟩
  simp;grind

theorem cutoffFrame (i : Nat) (lo:16≤i) : (after sc x useCap).value i=x.value i := by
  simp only [after,useCap,act,setV,Adr.atReg,put]
  repeat first | split | omega | rfl

#print axioms cutoffPrice
#print axioms cutoffFrame
end PortChart.Cutoff
