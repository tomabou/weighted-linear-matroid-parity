import PortClockChart

/-! The concrete first-hit clock transition, from the actual raw
deadline receipt to a bumped, charged session on the same machine. -/
namespace PortClockShift
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart
open ParityPrice (Lex half)
open ParityGuard (Role move Closed)
open PortIndexPacket (price)
open PortLaunch.Records (ptr base)
open TensorBlocks (Table)
open StencilPort (header)
open PortRoster (Layout Roster)
open PortRecordStart (classAt original roles output Payload)
open PortScanArena (Arena Protected Masked)
open PortRecordBank (Trees)
open PortLaneColdLaunch (Init)
open PortLaneActual (task)
open PortScanRecovered (roster pool labels)
open PortWalkPath (Prepared)
open PortFreshBank (Session)
open PortLaunch (desk frontline)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {x y z m v w : Ctrl F P} {t : Table} {trees : Trees} {D : Job F P} {cost : Cmd}
  {prior : PortRosterBootPC.Ready t cost D x} {δ : Lex P} {e : Nat×Nat}

abbrev Active (prior : PortRosterBootPC.Ready t cost D x) (δ : Lex P) (z : Ctrl F P) :=
  Prepared t D.u D.d (labels D) prior.toSorted.log (PortScanRecovered.start D) z
    (roster D) (prior.toSorted.sample.s.tick δ) (pool x t D) prior.opened.schedule.record

abbrev Ticking (prior : PortRosterBootPC.Ready t cost D x) (δ : Lex P) (z : Ctrl F P) :=
  Session t D.u prior.opened.schedule.record D.sc (PortPivot.normalized D.u) D.u.rows
    (ParityBud.ends (SinglePortStart.ordinary D.u ++ SinglePortStart.units D.u))
    (prior.toSorted.sample.s.tick δ) ((frontline D.u D.sc t x).shift δ) z (pool x t D)

abbrev Silent (_prior : PortRosterBootPC.Ready t cost D x) :=
  Closed (desk D.u D.sc t x).s.g (desk D.u D.sc t x).shelf.M

abbrev Opened (prior : PortRosterBootPC.Ready t cost D x) (δ : Lex P) :=
  ¬Closed (prior.toSorted.sample.s.tick δ).desk.s.g (prior.toSorted.sample.s.tick δ).desk.shelf.M

structure Landed (prior : PortRosterBootPC.Ready t cost D x) (e : Nat×Nat)
    (z : Ctrl F P) : Prop extends Chart prior (chosenTime prior e) z where
  tick : prior.toSorted.sample.timed D.sc=some (chosenTime prior e)
  winner : (FiveScan.run (task prior)).winner=some e
  value : z.field 1=FiveScan.lookup (task prior) e
  endpoints : pair z=PortLaneProofBill.orient (task prior) e
  ready : Silent prior →
    0<chosenTime prior e ∧ Ticking prior (chosenTime prior e) z ∧ Opened prior (chosenTime prior e)

theorem propagate (p : Init (2*D.N) prior y trees) (wide : 128≤header t)
    (g : Protected t D.u (x.index 2) y z)
    (a : Committed t D.u (original D) (task prior).g.role δ z w) :
    Active prior δ w ∧
      (Silent prior → prior.toSorted.sample.timed D.sc=some δ →
        0<δ ∧ Ticking prior δ w ∧ Opened prior δ) := by
  have pre := g.prepared p.1.arena p.1.chart.charged
  have ar := g.arena p.1.arena
  have mask := a.mask wide ar
  have b := (a.shield wide (x.index 2)).buffer ar pre.resident.buffer
  have next := mask.prepared pre b
  refine ⟨⟨next.resident,⟨next.loaded.space,next.loaded.stored,next.loaded.stock.toReady.tick δ,
    next.loaded.stock.account⟩,next.meter.tick δ,next.matrix⟩,?_⟩
  intro silent timed
  have sess := mask.session (g.session p.1.arena p.1.chart.armed) b.live.dim
  obtain ⟨positive,fresh,opened⟩ := prior.toSorted.shifted silent timed
  exact ⟨positive,sess.tick δ fresh.ready.live,opened⟩

theorem moveRun (p : Init (2*D.N) prior y trees) (wide : 128≤header t)
    (g : Protected t D.u (x.index 2) y z)
    (tape : ∀ i,128≤i → i<x.index 2 → z.index i=y.index i)
    (won : (FiveScan.run (task prior)).winner=some e)
    (out : pair z=PortLaneProofBill.orient (task prior) e)
    (value : z.field 1=FiveScan.lookup (task prior) e)
    (high : 128≤z.index 101) (fee : price z (z.index 101)=FiveScan.due (task prior) e) :
    ∃ w, Runs D.sc D.u (commit t) z w (3086*D.u.n+47) ∧ Landed prior e w := by
  have active := g.prepared p.1.arena p.1.chart.charged
  have safe : 103≤queueBase t D.u := by
    have := PortLaunch.Records.apart t D
    have := D.positive
    unfold Job.N at *
    omega
  have cols (j) (m : j<4*D.u.n) :=
    active.resident.data j (show j<64*D.u.n by omega)
  obtain ⟨w,c,a⟩ := commitRun D.sc (task prior).g.role active.resident.layout
    active.resident.buffer.live.factors.dim wide safe cols (clockCode prior) (by exact Nat.le_trans (by decide) high)
  have eq : delta D.sc z=chosenTime prior e := congrArg (half D.sc) fee
  rw [eq] at a
  obtain ⟨b,k⟩ := propagate p wide g a
  have ar := g.arena p.1.arena
  have ok := g.signed p.1.arena p.1.chart.signed
  have payload := a.payload (retained p g tape) (allLabels prior)
  have low := a.image.layout.roles
  have top : 128≤roles t D.u := by
    have := PortScanArena.below t D.u
    have := PortScanArena.order t D.u
    unfold roles;omega
  refine ⟨w,c,⟨a.arena wide ar,a.signed ok,payload,a.pointer,b,
    b.resident.buffer.live.factors.dim,a.amount,a.image⟩,timeExact won,won,
    (congrFun a.field 1).trans value,?_,fun m=>k m (timeExact won)⟩
  rw [pair,a.keep _ (by decide) (by omega),a.keep _ (by decide) (by omega)]
  exact out

#print axioms propagate
#print axioms moveRun

end PortClockShift
