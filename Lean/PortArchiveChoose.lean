import PortArchiveClock
/-! The paid selector with literal q charges under the previous tariff. -/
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
open PortStrips (screen color quick fee quiet Pending Decision)
open PortCue (ActiveClaims)

theorem withPrices (t : Table) {n} (pos : 0<n) (reads : Nat) :
    320*physical n*packet t n +
      ((costOf t n reads+PortShadow.fee n+1740*physical n+320*physical n*packet t n+1)+(410*physical n+53))
      ≤ fee t n reads := by
  have lo := Nat.mul_le_mul_left (physical n) (show 68≤packet t n by unfold packet;omega)
  have many : 64≤physical n := by unfold physical;omega
  have fixed := Nat.mul_le_mul_right (packet t n) many
  unfold fee costOf PortShadow.fee
  rw [Nat.mul_assoc 1024,Nat.add_mul (physical n),Nat.add_mul (338*physical n),Nat.mul_assoc 320,
    Nat.mul_assoc 338,Nat.mul_assoc 6,Nat.add_mul,Nat.one_mul]
  omega

theorem Stock.choose (st : Stock t D R s x r c)
    (h : Pending t D R d S s x r A rs E c) (wide : 128≤header t) :
    ∃ y i j δ,
      Runs D.sc D.u (PortEpochRoute.select t) x y (fee t D.u.n (FiveScan.reads h.state.page.shot.task)) ∧
      0≤δ ∧ h.state.page.timed D.sc=some δ ∧
      Decision t D R d S s y r A rs E (c.advance δ) i j ∧
      Stock t D R s y r (c.advance δ) ∧ Paper D.u.n R x y := by
  obtain ⟨v₀,m,k,g,g₀⟩ := h.state.screenGap wide
  have stk := st.move g₀ k
  have a₀ := Paper.parked g₀ D.positive
  cases e : post c.desk with
  | some win =>
    obtain ⟨i,j⟩ := win
    obtain ⟨y,u,z,g₁⟩ := k.colorGap wide g e
    have a := Runs.no (g.testHit e).1 (Runs.skip D.sc D.u v₀)
      ((PortShadow.world t ;;ₚ advanceOnly t) ;;ₚ PortStrips.screen t)
    have nz : post c.desk≠none := by rw [e];simp
    refine ⟨y,i,j,0,(m.seq (a.seq u)).mono (quick t D.positive _),
      Std.le_refl _,h.state.instant nz,⟨?_,h.clear.shift _,ActiveClaims.shift h.owns _,h.invoice⟩,
      (stk.move g₁ z.toState).zero,a₀.trans (.parked g₁ D.positive)⟩
    change PortStrips.Tagged t D.u R d S c.ledger s y r (c.log.tick 0) c.pool c.archive D.sc A rs E
      (c.line.shift 0) (c.purse.tick c.line.desk c.line.mark 0) (c.now D) i j
    rw [PortPriorityWitness.tickZero,PortPriorityWitness.shiftZero,PortStrips.zeroBook]
    exact z
  | none =>
    have closed := quiet h.state.circuit.phase.base.armed.ready.live e
    obtain ⟨l,b,j₀,_,_,_,day,cir,p,pos,time,notClosed,prev,signed,p₁⟩ :=
      PortShadow.worldRunGap D k.circuit k.shape.panel wide (PortRefresh.pendingSize k.circuit) closed k.signed
    let δ := period D.sc D.u.n c.desk l
    have after : State t D.u R d S c.ledger s b r (c.log.tick δ) c.pool c.archive D.sc A rs E
        (c.advance δ).line (c.advance δ).purse (c.now D) := by
      have bd := k.shape.board.copy prev
      exact ⟨cir,⟨p,⟨bd.pos,bd.B,bd.D,bd.N,bd.E,bd.rows,bd.cols⟩,k.shape.dir⟩,signed⟩
    obtain ⟨b₁,j₁,born,funds,p₂⟩ := stk.record k.circuit.phase wide pos after day p₁
    obtain ⟨z,n,b',f',p₃⟩ := born.screenGap wide
    have found : post (c.line.shift δ).desk≠none :=
      fun silent=>notClosed (quiet cir.phase.base.armed.ready.live silent)
    obtain ⟨⟨i,j⟩,eq⟩ := Option.ne_none_iff_exists'.mp found
    obtain ⟨y,u,z',p₄⟩ := b'.colorGap wide f' eq
    have a := Runs.yes (g.testMiss e) ((j₀.seq j₁).seq n) skip
    obtain ⟨price,date⟩ := h.state.deferred e
    refine ⟨y,i,j,δ,(m.seq (a.seq u)).mono (by rw [price];exact withPrices t D.positive _),
      Std.le_of_lt pos,date.trans time,⟨z',h.clear.shift δ,ActiveClaims.shift h.owns δ,h.invoice⟩,
      (funds.move p₃ b').move p₄ z'.toState,
      ((a₀.trans p₂).trans (.parked p₃ D.positive)).trans (.parked p₄ D.positive)⟩

#print axioms withPrices
#print axioms Stock.choose

end PortArchiveRoute
