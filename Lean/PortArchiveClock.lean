import PortArchivePaper
/-! Uncapped search now pays and updates the actual compact charges, not
only the two prices at each active label. The old routes are retained. -/
namespace PortArchiveRoute
open PortStrips (Node Reach scratch stash stashRun mount resume resumeFee startFee land)
open PortGrowth (Steady Shift)
open PortSeat (Locator Locked)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortGauge.Trim.Yard (vault)
open PortWorld
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key Word sweep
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


open PortRefresh (Filled)
open PortDeadlineMerge (key)
open PortRole (bank)
open PortZero (post)
variable {i j : Nat}

open PortOrder (contact Branch)
open PortClockShift (pair Stable)
open PortChart.Replay (jumped hop hopRun)
open PortClip (capture)

open BoardCalendar (Sample)
open PortLedger (UniqueIn)
open ParityPrice (Lex)
open PortRefresh (task period)
variable {δ : Lex P}
open PortAtlas (Cycle)
variable {c b : Cycle F P} {prev cur later : PortPrefix.Book F P}
open PortGauge.Trim.Yard.Files.Repair (Ready)
open PortGauge.Trim.Yard.Files.Repair.Rise (Slotted)
open PortStrips (Parked State)
variable {addr past : Nat→Nat} {routes : Nat→List Nat} {storage : Nat→Nat→List Nat}
open PortGauge.Trim.Yard.Files.Repair (Accounted advanceOnly)
open PortGauge.Trim.Yard (vault roof endBox)
open PortSeat (table handle depot)
open PortChart.Exit (OpenPhase)
open PortChart.Exit (Season)
open PortChart.Exit.Reopen (bud)
variable {n e : Nat}

theorem Stock.zero (p : Stock t D R s x r c) : Stock t D R s x r (c.advance 0) :=
  p.adapt (PortPriorityWitness.shiftZero _) (PortStrips.zeroBook _ _)

theorem Stock.rise (p : Stock t D R s x r c) (phase : OpenPhase D.sc D.u c.line c.purse)
    (dis : c.desk.discover=some (i,j)) (fr : Parked D.u.n R x y)
    (after : State t D.u R d S v s y r q xs archive D.sc A rs E (c.wake i j).line c.purse z₀) :
    Stock t D R s y r (c.wake i j) := by
  obtain ⟨⟨rs,fs,g,l⟩,loc,m,f,p,sl⟩ := p
  have v := phase.base.armed.ready.live
  obtain ⟨_,_,idle,_,edge⟩ := v.discovered dis
  have a := (ForestLine.Executable.Shelf.places v.sparse edge).2
  have paper := Paper.parked fr D.positive
  have b := fun i hi => p.plan.bound _ (PortGrowth.donor phase.base.escrow.layout (i:=i) hi)
  refine ⟨⟨rs,fs,?_,paper.locked l b⟩,paper.locator loc,m,f,
    p.parked fr after.shape.panel after.circuit.prepared.resident.buffer after.circuit.tags,sl⟩
  exact ⟨g.roots.awake _ _,g.folios.awake _ _,g.both,g.prior.awake phase.base a idle _,
    g.escorts,⟨g.cab.top,g.cab.kept⟩,g.season.wake v a idle _,g.basis⟩

theorem Stock.record (p : Stock t D R s x r c) (h : OpenPhase D.sc D.u c.line c.purse)
    (wide : 128≤header t) (pos : 0<δ)
    (after : State t D.u R d S v s y r q xs archive D.sc A rs E (c.advance δ).line (c.advance δ).purse z₀)
    (day : key y 10=δ) (fr : Parked D.u.n R x y) :
    ∃ z,Runs D.sc D.u (advanceOnly t) y z (1740*D.N) ∧
      State t D.u R d S v s z r q xs archive D.sc A rs E (c.advance δ).line (c.advance δ).purse z₀ ∧
      Stock t D R s z r (c.advance δ) ∧ Paper D.u.n R x z := by
  obtain ⟨⟨r₀,s₀,g,l⟩,loc,i,j,m,sl⟩ := p
  have ready : Ready t D.u R y s r c.purse (c.desk.bump δ) c.line.mark i j :=
    m.parked fr after.shape.panel after.circuit.prepared.resident.buffer after.circuit.tags
  obtain ⟨z,se,new,keep⟩ := ready.advanceOnly D.sc wide h.base.escrow.toNetwork h.base.ports day
  obtain ⟨saved,low,values⟩ := unchanged keep D.positive wide
  have tall : 128≤R := (after.shape.panel.geo wide).2.2.2
  have board := after.shape.board.copy (y:=z) (fun i lo hi =>
    low i (by unfold PortStrips.base at lo;omega) (by unfold PortStrips.output at hi;omega))
  have st := after.circuit.keep saved (fun i b e=>low _ (by unfold mark at b;omega)
    (by unfold mark at e;omega))
  have newP := (Paper.parked fr D.positive).trans (Paper.paid keep D.positive)
  have b := fun i hi => m.plan.bound _ (PortGrowth.donor h.base.escrow.layout (i:=i) hi)
  have k := newP.locked l b
  refine ⟨z,se,⟨st,⟨new.plan,board,after.shape.dir⟩,
    PortShadow.SignedAt.transport after.signed after.shape.panel.bound (fun i lo hi=>values i (by omega))⟩,
    ⟨⟨r₀,s₀,?_,?_,?_⟩,newP.locator loc,i,j,new,sl⟩,newP⟩
  · exact ⟨g.roots.clock ⟨h.base,h.free,h.even⟩ δ,
      g.folios.clock h.base h.even g.cab δ,g.both,g.prior.clock h.base δ,
      g.escorts.tick c.line δ,g.cab.shift δ,
      Season.fromPaid (g.season.shifted h.base h.forward pos),g.basis⟩
  · exact fun i j=>k.content i j
  · exact fun i j=>k.holds i j

#print axioms Stock.zero
#print axioms Stock.rise
#print axioms Stock.record

end PortArchiveRoute
