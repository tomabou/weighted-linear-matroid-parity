import BoardChronicleStockRise
namespace PortEpoch.Later
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical Word
open PortChart.Exit
open PortBill (physical)
open ForestLine.Executable (Desk Frontline)
open TensorBlocks (Table)
open PortPivot (Bid)
open PortPrefix (Book)
open PortController (grand)
open PortGauge.Reroll (control)
open BoardCalendar (Sample Log)
open PortLedger (cuts Record created)
open PortFreshPairs (demand)
open PortEpoch.Physical.Reader.Clean.Dawn (Ticket)
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {V W : Book F P} {t : Table} {x y : Ctrl F P}
  {g : Awake t sc u V x} {E : Record} {label : Nat→Nat} {pts : List (Sample F P)}
  {l : Log F P} {xs : List Nat} {i j k n m : Nat}
open PortFreshBank (base top)
open PortScanArena (mark)
open PortRole (Duplex bank)
open PortGauge.Trim.Yard (vault facts)
open PortGauge.Reroll (controlFloor)
open PortEpoch.Physical.Reader.Clean (stripe)
open PortOuterDebit (put)
open PortUnary.Signed (instantaneous)
open PortPrefix (Extends size)
open RoundState.Rotor (Debit)
variable {lbl:Nat→Nat}

theorem Resources.rouseFull (p:Resources g E label pts l xs)
    (no:g.X.line.desk.meet=none)
    (disc:g.X.line.desk.discover=some (i,j))
    (wide:128≤StencilPort.header t) (win:PortClockShift.pair x=(i,j)) (legal:u.Legal) :
    let clk:=instantaneous sc g l p.paid.same
    let W:=put V clk.shot
    let log:=l.wake (g.X.line.pool j) i j
    ∃y lbl, ∃h:Awake t sc u W y,
       Runs sc u (PortRouse.cmd t) x y (1334*physical u.n+246) ∧
       Account u.n W ∧ Extends V W ∧ size V<size W ∧ V.log.outer.length<W.log.outer.length ∧
       Resources h E lbl (pts++[clk]) log xs ∧ h.current.deficit=g.current.deficit ∧
       h.X=g.X.rise i j ∧ Duplex u.n g.R x y ∧ h.R=g.R ∧ h.num=g.num ∧ h.past=g.past ∧ Debit g.ready E (g.X.rise i j) E .edit := by
  obtain ⟨y,lbl,h,run,m,acct,ext,strict,gain,new,deficit,_,_,eq,ss,ar,_,_,_,_,num,past,de⟩:=
    PortRouse.booked g p.paid no disc wide win legal
  exact ⟨y,lbl,h,run,acct,ext,strict,gain,p.woke m h new eq ss ar num,deficit,eq,m,ar,num,past,de⟩

#print axioms Resources.rouseFull
end PortEpoch.Later

