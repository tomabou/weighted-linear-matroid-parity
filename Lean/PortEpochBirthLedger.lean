import PortEpochBirthLineage
import PortEpochBirthAction

namespace PortEpoch.Later.Selection
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key read
open PortBill (physical)
open TensorBlocks (Table)
open StencilPort (header)
open ForestLine.Executable (Desk Shelf)
open PortLaunch.Records (ptr)
open PortRole (bank Words)
open PeelArray (Block)
open PortScanTariff (packet)
open PortZero
open PortStrips
open PortRefresh (Plan Prices Filled)
open PortOwnerView (AwakeView)
open PortPrefix (Book)
open PortRoster (Roster)
open FiveStore (Store eval)
open FiveBound (width)
open ParityGuard (Role covered)
set_option maxHeartbeats 2400000
set_option maxRecDepth 7200
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y z v : Ctrl F P} {t : Table}
  {i j k n A B T R p X Y d₀ : Nat} {xs ys zs : List Nat} {a d : Desk F P}
  {V : Book F P} {s : Store F} {r : Roster} {ms ds : Nat→Option Nat}


open PortScanArena (Arena Protected mark)
open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files (priceAt rootCell)
open PortChart.Exit (Books)
open PortArm.Donor (Tagged)
open PortRefresh (queue heap)
open PortDeadlineMerge (key)
variable {num past : Nat→Nat} {w : Books P}

open PortController (step program join)
open PortSplitPC (chunk)
variable {full start p₀ : Program} {quiet pi pp cross lag : Nat} {c : Cmd} {d₁:Check}
open PortOwnerView (Cached Fence)
open PortLedger (Record)
open BoardCalendar (Sample Log)
variable {E:Record} {label:Nat→Nat} {pts:List (Sample F P)} {l:Log F P}
  {g:Awake t sc u V x} {W:Book F P}
open RollKernel (Recipe)
open PortTracked (body)
variable {K fuel deg extra reject ret final : Nat} {price:Cmd} {mid gap tail site piStart crossStart:Program}
  {a₀:Recipe .rect (2*K) (4*K+1)}
open PortChart.Exit.Chronicle (command)
open PortEpoch.Physical.Recut (routine routineFee observed Printed ordinaryRun)
open PortClockShift (pair)
open ForestLine.Executable (Frontline Cutout)
variable {D:Record} {label':Nat→Nat} {f:Frontline F P} {cut:Cutout} {s₁ s₂:Store F} {p₁ p₂:Nat}

open PortChart.Exit.Chronicle (Action Patch reward)
open PortEpoch.Physical.Recut (note paidLayers recorded layers stage)
open PortPulseRetire (retired)
open PortPrefix (size Extends)

open PortChart.Exit.Chronicle (Active)
open PortChart.Exit.RoundState.Rotor (Debit)
open PortChart.Exit (latch)
open PortFreshPairs (demand)
open PortEpoch.Physical.Recut (ordinary)

abbrev nextLog (l:Log F P) (i j k:Nat) :=
  l.fold (l.desk.indexedFork i j) (2*k) (2*k+1)


theorem logNext {m:Nat→Option Nat}
    (live:l.desk.LiveState sc)
    (pol:l.desk.s.Plan cut (2*k) (2*k+1))
    (rev:l.Reversible m) (cov:l.Covered) (uni:l.Uniform)
    (stock:PortFreshLog.Stock (physical u.n) (PortBill.lines u.m u.n) D l (k::xs))
    (up:demand E=demand D+1) :
    let l' := l.fold cut (2*k) (2*k+1)
    BoardCalendar.Adjust sc l l' ∧
      l'.Reversible (Desk.Response.fuse.next l.desk cut (2*k+1) m) ∧
      l'.Covered ∧ l'.Uniform ∧
      PortFreshLog.Stock (physical u.n) (PortBill.lines u.m u.n) E l' xs := by
  obtain ⟨fr,nt,nd,_⟩:=stock.toReady.fresh cut
  refine ⟨.edits (.fold live pol fr nt nd),rev.folded live pol,BoardCalendar.Log.coveredFold cov,
    uni.fold pol fr,⟨stock.toReady.fold cut,?_⟩⟩
  have prev:=stock.account
  rw [List.length_cons] at prev
  omega

theorem receiptBasis (g:Awake t sc u V x)
    (act:command g.X.line i j=.fuse) (k:Nat) :
    let c:=g.X.line.desk.indexedFork i j
    (g.X.fuse i j (2*k) (2*k+1)).line=latch g.X.line c (2*k) (2*k+1) ∧
    (g.X.fuse i j (2*k) (2*k+1)).book=g.X.book.folder g.X.line.desk c (2*k) (2*k+1) := by
  have h:g.X.line.desk.route g.X.line.mark (g.X.line.desk.indexedFork i j)=.fuse:=act
  constructor
  · change g.X.line.fuseAt i j (2*k) (2*k+1)=_
    unfold Frontline.fuseAt
    dsimp only
    rw [h]
    rfl
  · change g.X.book.respond g.X.line.desk _ _ _ (g.X.line.desk.route g.X.line.mark (g.X.line.desk.indexedFork i j))=_
    rw [h]
    rfl

theorem booked (legal:u.Legal) (pre:Secure g D label pts l (k::xs))
    (hit:g.X.line.desk.meet=some (i,j))
    (same:g.X.line.desk.ancestorAt i=g.X.line.desk.ancestorAt j)
    (act:command g.X.line i j=.fuse)
    (p q:Nat)
    (h:Awake t sc u (Physical.Recut.note V u.n g.s g.X.line.desk g.d g.ds
      (g.X.line.desk.indexedFork i j) k p q) y)
    (born:h.X=g.X.fuse i j (2*k) (2*k+1)) :
    let W:=Physical.Recut.note V u.n g.s g.X.line.desk g.d g.ds
      (g.X.line.desk.indexedFork i j) k p q
    let L:=l.fold (g.X.line.desk.indexedFork i j) (2*k) (2*k+1)
    ∃ E tag, AwakeBooked h E tag pts L ∧
      PortFreshLog.Stock (physical u.n) (PortBill.lines u.m u.n) E L xs ∧
      Range u h.X.line.desk h.X.book E xs ∧ Account u.n W ∧ Extends V W ∧ size V<size W ∧
      h.X.line.desk.shelf.B=g.X.line.desk.shelf.B := by
  let c:=g.X.line.desk.indexedFork i j
  let z:=g.X.fuse i j (2*k) (2*k+1)
  let L:=l.fold c (2*k) (2*k+1)
  obtain ⟨_,inputs⟩:=ordinary g pre.toResources pre.deep hit same
  obtain ⟨E,tag,debit,next,up,front,keys,pay⟩:=g.ready.issueOne pre.paid.active hit same inputs.fresh act
  obtain ⟨action,grows,held⟩:=billPress V u.n g.s g.X.line.desk g.d g.ds c k p q inputs.stem pay
  have journal:=pre.paid.jrn.still held
  obtain ⟨cash,cost,ext,_⟩:=pre.paid.cash.step debit.strict action next journal legal ⟨h.s,h.prior⟩
  have decrease:=debit.children
  have reserve:=pre.paid.reserve.step debit.strict (by omega) action
  have live:l.desk.LiveState sc:=by rw [pre.paid.same]; exact g.ready.state.mounted.st.armed.ready.live
  have pol:l.desk.s.Plan c (2*k) (2*k+1):=by rw [pre.paid.same];exact inputs.pol
  obtain ⟨path,rev,cov,uni,stock⟩:=logNext live pol pre.paid.re pre.paid.cov pre.paid.uniform pre.stock.stock up
  have ready:=receiptBasis g act k
  rw [pre.paid.same] at rev
  have desk:L.desk=h.X.line.desk:=by
    rw [born,ready.1]
    change l.desk.clip c (2*k) (2*k+1)=_
    rw [pre.paid.same];rfl
  refine ⟨E,tag,⟨⟨?_,?_,journal,pre.paid.tail.advance path,desk,?_,cov,uni⟩,?_⟩,stock,
    ?_,cost,ext,grows,?_⟩
  · rw [born];exact next
  · rw [born];exact cash
  · rw [born,ready.1];exact rev
  · rw [born];exact reserve
  · refine pre.limit.pop ?_ ?_ front
    · rw [born,ready.1]
      intro j mem
      rcases (Shelf.axisRead (s:=g.X.line.desk.shelf)
        (d:=g.X.line.desk.tag c (2*k) (2*k+1))).mp mem with old|new
      · exact .inl old
      exact .inr new.2
    · rw [born,keys]
      intro j mem
      rcases List.mem_cons.mp mem with rfl|inCs
      · exact .inr (Nat.le_refl _)
      exact .inl inCs
  · rw [born];exact debit.basis

#print axioms booked
end PortEpoch.Later.Selection

