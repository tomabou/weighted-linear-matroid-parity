import PortWorldReady
import PortRefreshContact

/-! Pin and read the exact first strict contact, including the raw
slot extraction and physical price fetch. Both prefix derivations
refer to one single paid execution. -/
namespace PortWorld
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

open PortClockShift (pair snapshot snapshotRun)
open PortRefresh (fetchRun fetchCost)
open PortLaneProofBill (orient)

def fire (t : Table) :=
  ((reserve t ;;ₚ PortWorldActual.contact t) ;;ₚ snapshot) ;;ₚ fetchCost

def fireFee (prior : Request t price D x) :=
  reserveFee D+((8*D.N+6*(FiveScan.reads prior.task+1))*packet t D.u.n)+26+10

structure Hit (a : Desk F P) (n : Nat) (e : Nat×Nat) (y : Ctrl F P) : Prop where
  labels : pair y=orient (PortRefresh.task n a none) e
  value : y.field 1=FiveScan.lookup (PortRefresh.task n a none) e
  amount : PortSignedCap.contactTime y=FiveScan.due (PortRefresh.task n a none) e

theorem fireRun {e : Nat×Nat} (p : Padded prior y trees) (wide : 128≤header t)
    (marks : PortCold.Sealed y) (won : (FiveScan.run prior.task).winner=some e) :
    ∃ z,Runs D.sc D.u (fire t) y z (fireFee prior) ∧ Hit prior.desk D.u.n e z ∧
      Link t D.u (x.index 2) y z := by
  obtain ⟨j,r,k,g⟩ := reserveRun p wide marks
  obtain ⟨c,l,_,winner⟩ := PortWorldDeadline.actual k wide
  obtain ⟨decode,val,fee,high,left,right,shield,tape,_⟩ := winner e won
  obtain ⟨d,s,stable,actual⟩ := snapshotRun D.sc D.u high left right
  have same := stable.keep 101 (by decide)
  obtain ⟨z,m,q⟩ := fetchRun D.sc D.u (x:=d) (by omega)
  have read : Link t D.u (x.index 2) j c := by
    refine ⟨shield,fun i lo hi=>tape i lo ?_⟩
    have near : PortRefresh.cold D.u.n (x.index 2)=(zone prior).R :=
      (PortRefresh.reserved (queueBase t D.u) (x.index 2) D.positive).1
    exact Nat.lt_of_lt_of_le hi (Nat.le_of_eq near)
  have snap : Link t D.u (x.index 2) c d :=
    Link.make wide (fun i h=>stable.keep i (by omega)) stable.val stable.field stable.res
  have after : Link t D.u (x.index 2) d z :=
    ⟨⟨fun i m _ _=>q.fix i (by omega) (by omega),fun _ _=>congrFun q.field _,
      fun i k _=>q.vals i (by omega) (by omega),q.res⟩,fun i m _=>q.fix i (by omega) (by omega)⟩
  refine ⟨z,((r.seq l).seq s).seq m,⟨q.pair.trans (actual.trans decode),
    (congrFun q.field 1).trans ((congrFun stable.field _).trans val),?_⟩,
    (((g.link wide).trans read).trans snap).trans after⟩
  rw [q.cost,same,PortDeadlineMerge.key,stable.val]
  exact fee

#print axioms fireRun
end PortWorld
