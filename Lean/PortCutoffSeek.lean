import PortCutoffPrepare
import PortChartSignedFire
namespace PortChart.Cutoff
open PortWorld
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortRecordBank (Trees)
open PortScanArena (Arena Protected mark)
open TensorBlocks (Table)
open StencilPort (header)
set_option maxHeartbeats 2600000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd} {prior : Request t price D x}
open PortRoster (Roster)
open ForestLine.Executable (Desk Frontline)
open PortClip (Circuit noted pending)
open BoardCalendar (Log)
open PortChart.Exit (Books)
open PortChart.Exit.Sweeper (Clear)
open PortPulse (Archive)
open PortPivot (Bid)
open FiveStore (Store)
open PortLedger (Record)
open PortRole (Words)
open PortRefresh (Plan Prices)
open PortScanTariff (packet)
open PortLaunch.Records (ptr)
open ParityGuard (Closed)
variable {u : Input F P} {R : Nat} {r : Roster} {a : Desk F P} {d : Bid}
  {z₀ : Record} {q : Log F P} {sc : Scalars P}
  {L : Type} {A : L→Nat→F} {rs : List L} {E xs : List Nat} {f : Frontline F P}
  {v : PortPrefix.Book F P} {s : Store F} {S : Labels} {w : Books P} {archive : Archive}


open PortStrips (Parked Preserved Shadow)
open PortChart.Exit.Sweeper (Realized)
open PortGauge.Trim.Yard.Files.Repair (Ready)
open PortChart.Exit.RoundState.Rotor (Sheet)
open ParityPrice (Lex)
variable {num past : Nat→Nat} {ms : Nat→Option Nat} {cap : Option (Lex P)}
  {X : Sheet F P} {i n : Nat}

def seek (t : Table) (enabled : Bool) := prepareCmd t ;;ₚ fire t enabled

def seekFee (t : Table) (n : Nat) (desk : Desk F P) (cap : Option (Lex P)) :=
  (330*PortBill.physical n+7*(FiveScan.reads (PortRefresh.task n desk cap)+1))*packet t n

theorem seekCost (b : Request t price D x) (cap : Option (Lex P)) :
    (28+(300*D.N*packet t D.u.n+1000*D.N))+fireFee b cap≤seekFee t D.u.n b.desk cap := by
  have low := Nat.mul_le_mul_left D.N (show 68≤packet t D.u.n by unfold packet;omega)
  have n : 64≤D.N := by unfold Job.N; have := D.positive;omega
  unfold fireFee reserveFee PortScanMeta.fee
  change _≤(330*D.N+7*(FiveScan.reads (PortRefresh.task D.u.n b.desk cap)+1))*packet t D.u.n
  rw [Nat.add_mul (330*D.N),Nat.add_mul (8*D.N),Nat.mul_assoc 300,Nat.mul_assoc 330,
    Nat.mul_assoc 8]
  omega

theorem seekRun (D : Job F P)
    (a : PortChart.Exit.RoundState.Rotor.Ready D.sc D.u X)
    (old : Realized X.line s)
    (p : PortGauge.Trim.Yard.Files.Repair.Ready t D.u R x s r X.book X.line.desk X.line.mark num past)
    (wide : 128≤header t) (few : X.line.desk.shelf.axes.length≤4*(8*D.u.n))
    (capLoad : Preloaded x cap) :
    ∃ z, Runs D.sc D.u (seek t cap.isSome) x z (seekFee t D.u.n X.line.desk cap) ∧
      Decoded X.line.desk D.u.n cap z ∧ Shield t D.u R x z ∧
      PortGauge.Trim.Yard.Files.Repair.Ready t D.u R z s r X.book X.line.desk X.line.mark num past := by
  obtain ⟨y,trees,b,l,formed,desk,_,marks,loaded,safe⟩ := prepare D a old p wide few capLoad
  obtain ⟨z,e,got,k,v,g⟩ := fireRun formed wide marks loaded
  have whole := safe.trans (Shield.ofLink k (p.plan.geo wide).2.2.2 v g)
  have paid := (l.seq e).mono (seekCost b cap)
  rw [desk] at paid got
  exact ⟨z,paid,got,whole,whole.ready wide p⟩
#print axioms seekCost
#print axioms seekRun

end PortChart.Cutoff
