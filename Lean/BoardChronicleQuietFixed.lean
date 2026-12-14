import BoardChronicleAwakeBill
import PortEpochSelectHooks
import PortChartGaugeYardGate
import PortArmSwept

namespace PortEpoch.Later
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical Word
open PortChart.Exit
open PortBill (physical)
open ForestLine.Executable (Desk)
open TensorBlocks (Table)
open PortRoster (Roster)
open PortPivot (Bid)
open PortPrefix (Book)
open FiveStore (Store)
open PortChart.Exit.RoundState.Rotor (Sheet Ready)
open PortChart.Exit.SignedSweep (populateVia populatedVia Flags)
open PortChart.Exit.Sweeper (Realized)
open PortOwnerView (View)
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {V : Book F P} {t : Table} {x : Ctrl F P}


open PortChart.Exit.SignedSweep (ring ringFee Pulse)
open PortChart.Exit.RoundState.Rotor (Tracked)
open PortOuterDebit (put)
open BoardCalendar (Sample Log)
open ParityGuard (Closed)
open ParityPrice (Lex)
open PortChart.Exit.Reopen (bud)
variable {y z : Ctrl F P} {δ : Lex P} {e : Store F} {D : Job F P}
  {d : PortLedger.Record} {g : Awake t sc u V x}

open StencilPort (header)
open PortChart.Exit.SignedSweep (Observed runView)
open PortCue (sweptBook)
open PortOwnerView (reshape)
variable {label : Nat→Nat}

open PortChart.Exit.Chronicle (Cash Tail Journal)
open PortPrefix (Extends size diff spent)
open RoundState.Rotor (Debit)
variable {l:Log F P} {pts:List (Sample F P)}


open Selection (Owned Index)
open PortOwnerView (Fence Cached)
open PortGauge.Reroll (control controlEq)
open PortGauge.Trim.Yard (roof fence gap endBox facts vault)
open PortGauge.Trim.Yard.Files (zeroCell priceAt)
open PortEpoch.Physical.Reader.Clean (Available stripe Dense)
open PortFreshBank (Stored Loaded)
variable {xs:List Nat}

/-- High cache and reserved blank links survive the signed pulse. -/
theorem AwakeArrival.fixed (q:AwakeArrival g y δ) (i:Nat)
    (high:PortOwnerView.Fence (physical u.n) g.R (vault u.n g.R) i ∨
      stripe u.n g.R≤i ∧ i<stripe u.n g.R+physical u.n) :
    y.index i=x.index i := by
  obtain ⟨b,c,p,shield,_,_,prog⟩:=q.device.seen
  have sh:=p.ready.bank.space.length
  have hi:=p.ready.bank.space.upper
  have bn:=p.ready.bank.space.nonzero
  have mul:=Nat.mul_le_mul_left (physical u.n) bn
  rw [Nat.mul_comm (physical u.n) 64] at mul
  have zone:PortStrips.InPark u.n g.R i := by
    unfold PortStrips.InPark
    unfold PortOwnerView.Fence PortOwnerView.index stripe at high
    omega
  have pg:y.index i=c.index i:=by
    rcases high with f|⟨lo,_⟩
    · exact PortOwnerView.kept prog i f
    · exact (prog.steady i (by unfold stripe at lo;omega)).1
  rw [pg,(shield.parked i zone).1]
  obtain ⟨a,h,e₀⟩:=p.trace
  unfold PortOwnerView.Fence PortOwnerView.index stripe at high
  exact (e₀.keep _ (by omega) (by omega)).trans (h.keep _ (by
    unfold PortGauge.Trim.Yard.Files.Repair.clearOf PortGauge.Trim.Yard.Files.Repair.flags zeroCell
    omega))

theorem AwakeArrival.directory (q:AwakeArrival g y δ)
    (area:control t u.n+17≤g.R) :
    y.index (control t u.n+17)=x.index (control t u.n+17) := by
  obtain ⟨b,c,p,shield,_,_,prog⟩:=q.device.seen
  have hd:=controlEq t u.n
  have hn:=p.ready.bank.space.nonzero
  have af:=PortGauge.Trim.Yard.low g.file.plan.space
  have hz:=PortScanArena.order t u
  refine (prog.low _ (by omega) (by omega)).trans (Eq.trans ?_ (p.low _ (by omega) (by omega)))
  by_cases eq:control t u.n+17=g.R
  · exact shield.low _ (by omega) (by omega)
  exact shield.store.idx _ (by omega) (by omega) (.inl (by omega))

theorem AwakeToll.high (q:AwakeToll g y z e δ) (i:Nat)
    (high:PortOwnerView.Fence (physical u.n) g.R (vault u.n g.R) i ∨
      stripe u.n g.R≤i ∧ i<stripe u.n g.R+physical u.n) :
    y.index i=x.index i := by
  refine (q.hit.fixed i high).trans (q.scan.steady.same i ?_ ?_)
  all_goals
    rcases high with hit|⟨lo,hi⟩
    · have :=Selection.fencePin g.strips.pos hit;omega
    have f:=fence g.R g.strips.pos
    have big:=gap g.R g.strips.pos
    have above:g.R+560*physical u.n≤vault u.n g.R:=by
      have :=(facts g.strips.pos).1
      unfold vault;omega
    have pos:physical u.n≤physical u.n*physical u.n:=
      Nat.le_mul_of_pos_right _ (by have :=g.file.bank.space.nonzero;omega)
    unfold endBox at f
    unfold stripe at lo hi;omega

theorem AwakeToll.cold (q:AwakeToll g y z e δ)
    (p:Resources g d label pts l xs) : Available t u g.R y g.X.book := by
  refine ⟨p.cold.toDense.move (fun i lo hi=>q.high i (.inr ⟨lo,hi⟩)),?_⟩
  have bound:PortScanArena.key t u.n=header t+8+physical u.n*12:=PortGauge.Deck.span _ _
  have b:=controlEq t u.n
  have a:=p.area
  have f:=fence g.R g.strips.pos
  have pos:=g.file.bank.space.nonzero
  unfold endBox at f
  exact (q.hit.directory a).trans ((q.scan.keep _ (by omega) (by omega) (by omega)).trans p.cold.pointer)

theorem AwakeToll.cache (q:AwakeToll g y z e δ)
    (p:Owned g d label pts l xs) :
    Cached y (physical u.n) g.R (vault u.n g.R) g.X.book :=
  p.cache.keep (by have :=g.file.bank.space.nonzero;omega)
    g.file.bank.link (fun i hit=>q.high i (.inl hit))

#print axioms AwakeArrival.fixed
#print axioms AwakeArrival.directory
#print axioms AwakeToll.cold
#print axioms AwakeToll.cache
end PortEpoch.Later

