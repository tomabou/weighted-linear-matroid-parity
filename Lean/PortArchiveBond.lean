import PortArchiveFollow
/-! A charged command appends real cap descriptors immediately after a birth. -/
namespace PortStrips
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

open PortAtlas (Cycle Page Tail amount weight extendMore appendStep)
open PortCue (Invoiced SettledLedger ActiveClaims)
open PortBill (lines)
open PortPulse (wakeAt)
open PortClockShift (pair)
open PortPrefix (spent diff Certified Extends size)
open PortRisenCalendar (nextGrowth sameStock exactStep)
open PortOuterDebit (put)
open FiveScanOuter (Chain Step Snapshot)
variable {c b : Cycle F P} {prev cur later : PortPrefix.Book F P}

open PortOrder (Quiet Word commands commandsRun endAt)
open PortFreshBank (Space Stored)
open PortRefresh (initial)
open PortShadow (Signed Static)
open PortClip (Encounter)
open PortChart.Replay (Untouched)
variable {k : Nat} {ys : List Nat}
open PeelArray (Block)
variable {n p l b₀ e : Nat}
open ForestLine.Executable (Shelf Clip)
open PortChart.Exit.Sweeper (scan probe sweep order)
open PortRoster (edit)
open PortRoster.Stem (active)
open PortRoster.Roles (Notice leftClass rightClass)
open PortClip (painted site)
variable {next old : Desk F P}
open PortCue (SweepReturn)
open PortPulse (renameAt)
open PortScanRecovered (roster labels)
open RollKernel (Recipe)
variable {K : Nat}
open PortClip (roots rootsFee Tested)
open PortCue (sweptBook)
open PortPulseRetire (retired)
open PortClip (released)
variable {o : FiveStore.Op F} {out : Store F} {γ ι : Nat}
open PortBill (cost)
open PortResidual (tariff)
open PortController (step join)
open PortTracked (body front back)
open PortNativePC (beginAt codeSite)
open PortScanBoot (middle)
open PortDispatchLedger (kernel)
open PortDispatchSteps (total)
variable {fuel deg reject ret cross : Nat} {left right gap tail : Program}
open PortSplitPC (chunk)
open PortCue (signedSite)
variable {a₀ : Recipe .rect (2*K) (4*K+1)}
open FiveStoreBudget (adds forced force credit)
open PortPulseRetire (edge ops)
open PortLedger (created absorbed expanded Outside)
open PortTrace (Schedule Annotation Ticket rankSlot stageSlot)
open PortChart.Exit.Sweeper.Evict (arity)
open FiveRoundsWork (Batch)
open PortPulse (book waiting pause discover)


open PortArchiveRoute (Stock Paper)
open PortGauge.Trim.Yard (vault roof endBox)
open PortGauge.Trim.Yard.Files.Repair (Safe Ready)
open PortGauge.Trim.Yard.Files.Repair.Rise (Slotted)
open PortChart.Exit.Reopen.Gauge
open PortSeat (Locked Locator)
open PortCue (Birth)
variable {routes : Nat→List Nat} {storage : Nat→Nat→List Nat}
  {addr past : Nat→Nat}

theorem stockFrame (pos : 0<n) (wide : 128≤header t)
    (s : PortGauge.Trim.Yard.Files.Space R (vault n R) (roof n R) (physical n) e)
    (fr : Safe x y R (vault n R) (physical n)) (eq : u.n=n) : Protected t u R x y := by
  subst n
  have g:=PortGauge.Trim.Yard.gap R pos
  have h:=(PortGauge.Trim.Yard.fence R pos).2.1
  have b:=s.upper
  unfold endBox at h
  refine ⟨?_,fun i _=>congrFun fr.field i,fun i _ _=>fr.val i (by omega),fr.res⟩
  intro i l _ outer
  rcases outer with l₁|l₂
  · exact fr.low s i (by omega) (by omega)
  · exact fr.high s i (by unfold PortGauge.Trim.Yard.Files.tail;omega)

structure Bond (t : Table) (D : Job F P) (R : Nat) (d : Bid) (S : Labels)
    (x : Ctrl F P) (r : Roster) (A : L→Nat→F) (rs : List L) (E : List Nat)
    (c : Cycle F P) (i j k : Nat) (ys : List Nat) (v : PortPrefix.Book F P)
    (out : Store F) (y : Ctrl F P) : Prop where
  prices : Prices t D.u y (rolled c i j k).desk
  signed : Signed D.u.n R y (rolled c i j k).desk (tagged c i j k)
  fixed : Static D.u.n R x y
  returned : SweepReturn t D.u R d S v out y (marked c i j k r) c.log ys
    (branchAt D.u c i j) D.sc A rs E (rolled c i j k) (tagged c i j k)
  stock : Stock t D R out y (marked c i j k r) (roll D.u c i j k ys c.log v)

theorem Node.issueBond (h : Node t D R d S s x r A rs E c i j) (wide : 128≤header t)
    (same : c.desk.ancestorAt i=c.desk.ancestorAt j)
    (held : ∀ k ys,c.pool=k::ys→x.index (scratch D.u.n R)=2*k)
    (chart : PortEpoch.Charts D c.line c.purse routes storage)
    (p : PortGauge.Trim.Yard.Files.Repair.Ready t D.u R x s r c.purse c.desk c.line.mark addr past)
    (sl : Slotted D.u.n c.purse addr) (done : Nat)
    (k : Nat) (ys : List Nat) (v : PortPrefix.Book F P) (out : Store F) (y : Ctrl F P)
    (pool : c.pool=k::ys)
    (got : Birth t D.u R d S v out x y r c.log ys c.archive D.sc A rs E c.line c.purse i j k routes) :
    ∃ z,Runs D.sc D.u (PortEpochRoute.attach t) y z (4000*physical D.u.n) ∧
      Bond t D R d S x r A rs E c i j k ys v out (jump z done) := by
  obtain ⟨z,run,safe,a,l⟩ := got.issueReady p.reg p.bank.toHome p.bank.keys sl (held _ _ pool)
  have sp:=a.bank.space
  have low:=(p.plan.geo wide).2.2.2
  have n:=sp.nonzero
  have pr:=stockFrame D.positive wide sp safe (u:=D.u) rfl
  have sameMark (j : Nat) (lo : mark D.u.n R≤j) (hi : j<mark D.u.n R+9*physical D.u.n) :
      z.index j=y.index j := by
    unfold mark at lo hi
    exact safe.low sp _ (by omega) (by omega)
  obtain ⟨q',cir,hist⟩:=got.out.trace
  have tail₀ : SweepReturn t D.u R d S v out z (marked c i j k r) c.log ys
      (branchAt D.u c i j) D.sc A rs E (rolled c i j k) (tagged c i j k) :=
    ⟨⟨q',cir.keep pr sameMark,hist⟩,got.out.clear,a.plan.words,got.out.names,got.out.ledger⟩
  have after : Stock t D R out z (marked c i j k r) (roll D.u c i j k ys c.log v) := by
    have m:=h.meeting same
    have st:=m.prepared.loaded.stock.toReady
    rw [pool] at st
    have fresh:=(st.fresh (c.desk.indexedFork i j)).1
    rw [m.session.desk] at fresh
    have charts := chart.fold m.phase m.clear h.hit same fresh
    refine ⟨⟨_,_,charts,?_⟩,safe.locator sp got.record.locator,_,_,a,l⟩
    change Locked z D.u.n R (c.purse.fuse c.line i j (2*k) (2*k+1)) (Stack.update c.line c.purse routes)
    have eq : c.line.desk.meet=some (i,j):=h.hit
    simp only [Stack.update,eq,got.ledger]
    exact safe.locked sp got.record.locked got.record.bound
  refine ⟨z,run,a.plan.prices,safe.signed sp got.signed a.plan.bound,?_,
    PortScrub.relocate done tail₀,after.jump done⟩
  intro l lo hi
  exact (safe.low sp l (by omega) (by omega)).trans (got.low _ lo hi)

#print axioms stockFrame
#print axioms Node.issueBond

end PortStrips
