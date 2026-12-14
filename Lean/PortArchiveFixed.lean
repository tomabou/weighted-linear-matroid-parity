import PortArchiveFollow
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
theorem advanceArchiveFixed (h : Charged t D R d S s x r A rs E c prev)
    (old:PortEpoch.Tied D c) (paid : Good c.ledger (c.now D))
    (m : Decision t D R d S s y r A rs E (c.advance δ) i j)
    (nn : 0≤δ) (date : h.ready.state.page.timed D.sc=some δ)
    (wide : 128≤header t) (neg : ¬test y (.le 36 37))
    (st : Stock t D R s y r (c.advance δ)) :
    ∃ b z,Runs D.sc D.u (PortRole.rise t) y z (886*D.N+159) ∧
      Charged t D R d S s z r A rs E b c.ledger ∧ b.desk.stock<c.desk.stock ∧ Good b.ledger (b.now D) ∧ PortEpoch.Tied D b ∧
      Stock t D R s z r b ∧ Paper D.u.n R y z ∧ b.pool=c.pool ∧ b.desk.shelf.axes=c.desk.shelf.axes ∧
      b.purse.cs=c.purse.cs ∧ b.purse.link=c.purse.link := by
  obtain ⟨z,r,after,hist,less,gap⟩ := m.riseGap wide neg
  have armed := st.rise m.atHit.circuit.phase (m.atHit.pi neg).2 gap after.state
  have step : Step h.ready.state.page.shot after.state.page.shot := exactStep nn date hist
  have ready := after.issue h.history rfl step
  have no := (m.atHit.pi neg).1
  have rest : (c.advance δ).desk.stock≤c.desk.stock := by
    rw [Desk.stock,Desk.stock,show (c.advance δ).desk.waiting=c.desk.waiting from rfl,no]
    simp
  refine ⟨_,z,r,ready,Nat.lt_of_lt_of_le less rest,⟨?_,paid.2⟩,
    (let w:=(old.advance h.ready.state.circuit.phase nn).awake m.atHit.circuit.phase (m.atHit.pi neg).2; ⟨w.chart,w.forest⟩),armed.adapt rfl rfl,.parked gap D.positive,rfl,rfl,rfl,rfl⟩
  change adds c.ledger.log.edits ≤ space (((c.advance δ).wake i j).now D)
  rw [sameCap]
  exact paid.1

theorem archiveChaseFixed (wide : 128≤header t) (h : Charged t D R d S s x r A rs E c prev)
    (old:PortEpoch.Tied D c) (small : Good c.ledger (c.now D))
    (d₁ : Decision t D R d S s y r A rs E (c.advance δ) i j)
    (nn : 0≤δ) (date : h.ready.state.page.timed D.sc=some δ)
    (st : Stock t D R s y r (c.advance δ)) (k : Nat) (lt : c.desk.stock<k) :
    ∃ z b i' j' m,Runs D.sc D.u (PortEpochRoute.chase t) y z m ∧
      toll t D h.ready.state.page.shot+m≤charge t D prev b.ledger ∧
      Finale t D R d S s z r A rs E b prev i' j' ∧ Good b.ledger (b.now D) ∧ PortEpoch.Tied D b ∧
      Stock t D R s z r b ∧ Paper D.u.n R y z ∧ b.pool=c.pool ∧ b.desk.shelf.axes=c.desk.shelf.axes ∧
      b.purse.cs=c.purse.cs ∧ b.purse.link=c.purse.link := by
  induction k generalizing prev c x y i j δ with
  | zero => omega
  | succ k ih =>
    obtain ⟨inc,ext,size⟩ := exactCharge h
    have cap := stepCharge h
    have ge : D.N≤weight D h.ready.state.page.shot := Nat.le_add_right _ _
    have eq : c.ledger.log.edits=prev.log.edits := by rw [h.paid];rfl
    have qr : c.ledger.log.queries=prev.log.queries := by rw [h.paid];rfl
    by_cases meet : test y (.le 36 37)
    · have result : Finale t D R d S s y r A rs E (c.advance δ) prev i j := by
        refine ⟨d₁,d₁.atHit.pp meet,h.history.valid,ext,size,?_,
          ⟨h.ready.state.page,⟨h.history.valid,h.history.log⟩,δ,nn,date,rfl⟩,eq,qr⟩
        change amount D prev+D.N≤amount D c.ledger
        omega
      refine ⟨y,c.advance δ,i,j,1,Runs.stop D.sc D.u meet _,?_,result,small,old.advance h.ready.state.circuit.phase nn,st,
        ⟨fun _ _ _=>rfl,fun _ _ _=>rfl⟩,rfl,rfl,rfl,rfl⟩
      change toll t D h.ready.state.page.shot+1≤charge t D prev c.ledger
      omega
    obtain ⟨next,w,r₁,paid,drop,more,carry,bank,g₀,q₀,a₀,c₀,l₀⟩ := advanceArchiveFixed h old small d₁ nn date wide meet st
    obtain ⟨v,l,o,δ',s₁,nn',date',d₂,st₂,g₁⟩ := bank.choose paid.ready wide
    change Runs D.sc D.u (PortEpochRoute.select t) w v (toll t D paid.ready.state.page.shot) at s₁
    obtain ⟨z,b',i',j',m,s₂,p,out,gt,dev,st₃,g₂,q₂,a₂,c₂,l₂⟩ := ih paid carry more d₂ nn' date' st₂ (by omega)
    have total := telescope t (show amount D prev≤amount D c.ledger from by omega) out.scan
    refine ⟨z,b',i',j',_,Runs.again meet (r₁.seq s₁) s₂,?_,
      ⟨out.here,out.pair,out.valid,extendMore ext out.grows,Nat.lt_trans size out.size,?_,
      out.moment,out.edits.trans eq,out.queries.trans qr⟩,gt,dev,st₃,(g₀.trans g₁).trans g₂,q₂.trans q₀,a₂.trans a₀,c₂.trans c₀,l₂.trans l₀⟩
    · rw [←total]
      omega
    have a := out.scan
    omega

theorem archiveDriveFixed (wide : 128≤header t) (h : Charged t D R d S s x r A rs E c prev)
    (old:PortEpoch.Tied D c) (small : Good c.ledger (c.now D)) (st : Stock t D R s x r c) :
    ∃ y b i j,Runs D.sc D.u (PortEpochRoute.drive t) x y (charge t D prev b.ledger) ∧
      Finale t D R d S s y r A rs E b prev i j ∧ Good b.ledger (b.now D) ∧ PortEpoch.Tied D b ∧
      Stock t D R s y r b ∧ Paper D.u.n R x y ∧ b.pool=c.pool ∧ b.desk.shelf.axes=c.desk.shelf.axes ∧
      b.purse.cs=c.purse.cs ∧ b.purse.link=c.purse.link := by
  obtain ⟨z,i,j,δ,k,nn,date,p,st',g⟩ := st.choose h.ready wide
  obtain ⟨y,b,i₀,j₀,_,r₁,e,q,small₀,ties,funds,kept,fixed⟩ := archiveChaseFixed wide h old small p nn date st' _ (Nat.lt_succ_self _)
  exact ⟨y,b,i₀,j₀,(k.seq r₁).mono e,q,small₀,ties,funds,g.trans kept,fixed⟩

#print axioms advanceArchiveFixed
#print axioms archiveChaseFixed
#print axioms archiveDriveFixed

end PortStrips
