import PortEpochDoorFinal
import PortEpochDoorAccess
import PortDeepAwakeToll
namespace PortEpoch.Physical.Door
open Lean.Grind ParityCode ParityPrice ParityMachine
open PortChart hiding physical
open PortBill (physical)
open PortController (grand)
open ForestLine.Executable (Frontline Desk)
open PortChart.Exit (Books)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files (priceAt zeroCell)
open PortEpoch.Physical.Reader.Bit (Mask ownerRow)
open PortEpoch.Physical.Sparse (requestDoor)
open PortScanArena (mark)
open TensorBlocks (Table)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6800
variable {F P:Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {t:Table} {u:Input F P} {R k:Nat} {x y z:Ctrl F P} {e:FiveStore.Store F}
  {rr:PortRoster.Roster} {s:Frontline F P} {w:Books P} {routes:Nat→List Nat}
  {storage:Nat→Nat→List Nat} {d:Desk F P} {ds:Nat→Option Nat} {f past:Nat→Nat}
  {δ:Lex P} {ask:Nat→Bool} {sc:Scalars P}

/-- At the price cap: selected door and visible core. The chart d
is the physical owner alias after the clock tick, the Books w are
before it, and the height and price banks have both already moved. -/
structure Tableau (t:Table) (u:Input F P) (R:Nat) (x:Ctrl F P)
    (e:FiveStore.Store F) (rr:PortRoster.Roster) (s:Frontline F P) (w:Books P)
    (routes:Nat→List Nat) (storage:Nat→Nat→List Nat) (d:Desk F P) (ds:Nat→Option Nat)
    (f past:Nat→Nat) (δ:Lex P) (k:Nat) (ask:Nat→Bool) : Prop where
  askFor : ∀j∈w.cs,ask j=true↔Child w j k
  size : x.index 1=physical u.n
  endAt : x.index 24=queueBase t u+physical u.n+(w.cs.reverse.filter ask).length
  row : x.index 26=ownerRow R u w k
  father : x.index 32=PortChart.Exit.Station.father s.desk (w.stalk k)
  gate : x.index 33=s.desk.s.entry (w.stalk k)
  tip : x.index 34=w.tip k
  count : x.index 35=2*grand u
  vaultAt : x.index 36=vault u.n R
  work : x.index 37=vault u.n R+8*(physical u.n*physical u.n)
  base : x.index 38=PortShadow.base u.n R
  extentAt : x.index 39=extent t u
  handleAt : x.index 40=PortSeat.handle u.n R
  queue : x.index 41=queueBase t u
  markAt : x.index 42=mark u.n R
  block : PeelArray.Block x.index (queueBase t u+physical u.n)
    ((w.cs.reverse.filter ask).map (priceAt (vault u.n R) f))
  mask : Mask x (queueBase t u) (physical u.n) u w k (requestDoor s w storage k)
  ready : Reader.Valid t u R x e rr (w.tick s.desk s.mark δ) d ds f past
  shelf : d.shelf=s.desk.shelf
  hooks : PortSeat.Hooks x u.n R (w.tick s.desk s.mark δ) routes
  cache : PortOwnerView.Floor x (physical u.n) R (vault u.n R) w
  door : x.index (PortOwnerView.index R (physical u.n)+1)=vault u.n R+8*(physical u.n*physical u.n)
  deep : PortDeep.Exact u.n R x d (w.tick s.desk s.mark δ)
  signed : PortShadow.Signed u.n R x d (w.tick s.desk s.mark δ)

#print axioms Tableau
end PortEpoch.Physical.Door


