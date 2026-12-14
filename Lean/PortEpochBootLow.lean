import PortEpochBootAboard
import PortEpochLane
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! A stocked and dimensionally bounded first collision, prepared and
paid on the actual launch path. -/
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
variable {orig : Ctrl F P} {boot : PortRosterBootPC.Ready t price D orig}
open PortAtlas (Panel Actual Evidence)
open PortScanRecovered (start)
open PortPivot (normalized)
open SinglePortStart (ordinary units)
open ParityBud (ends)

open PortOrder (Emit spare Turn Fixed guardAt avoidAt firstReg secondReg side tag inRange exactRange
  headEq weakOrder tailList)
open PortController (span)
open ParityPriceDigits (count)
variable {row : Bool} {reg : Nat} {data : List Nat}



namespace Boot
open PortGauge.Trim.Yard (vault roof)
open PortGauge.Trim.Yard.Files (Space)
open PortGauge.Trim.Yard.Files.Repair (BootFrame installBootRun installBoot installFee)
open FiveBound (width)
open PortScanArena (limit)

open PortArchiveRoute (Stock)

open PortResidual (monotone)
open PortLaneColdLaunch (cursor)
open PortEpoch (booked)


open PortOrder (Observed)
theorem leadBounded (wide : 128≤header t) (h : PortOrder.Observed boot δ x i j trees) :
    ∃ y b i' j' v, Runs D.sc D.u (lead t) x y
      (leadFee t D (PortZeroBill.log boot) b.ledger+(2+installFee D.u.n)) ∧
      Reach t D (orig.index 2) D.d (labels D) (start D) v (roster D)
        (normalized D.u) D.u.rows (ends (ordinary D.u ++ units D.u)) b (PortZeroBill.log boot) i' j' ∧
      Node t D (orig.index 2) D.d (labels D) (start D) y (roster D)
        (normalized D.u) D.u.rows (ends (ordinary D.u ++ units D.u)) b i' j' ∧
      Good b.ledger (b.now D) ∧ PortEpoch.Tied D b ∧
      Stock t D (orig.index 2) (start D) y (roster D) b ∧ Lane D b (start D) ∧
      (test y (.le 70 71) ↔ b.desk.ancestorAt i'≠b.desk.ancestorAt j') := by
  obtain ⟨v,b,l,m,e,n,f,ok,low⟩:=PortAtlas.boundFirst wide h
  obtain ⟨z,u,pre,g⟩:=place n f wide
  obtain ⟨y,k,r,test⟩:=pre.testRoots wide
  have blank:=n.atHit.toPanel.blank
  obtain ⟨y',p,r',st,flag⟩:=startRun wide r blank n.atHit.toPanel.bare ok
  exact ⟨y',b,l,m,y,(e.seq (u.seq k)).seq p,⟨r,test,n.valid,n.grows,n.size,n.whole,f.edits,f.reads⟩,
    r',g,⟨ok,PortChart.Exit.Chronicle.cold blank⟩,st,launchLane boot n.atHit.toPanel low,flag.trans test⟩


theorem entryBounded (a : Recipe .rect (2*K) (4*K+1)) (price : Cmd)
    (cross : Nat) (right : Program) (reject ret : Nat) (gap tail : Program)
    {prior₀ : PortRosterBootPC.Ready a.tab price D orig}
    (h : Observed prior₀ δ x i j trees) (wide : 128≤header a.tab)
    (pc : x.pc=PortOrderPanel.resume a price)
    (margin : minimum a≤fuel) (deg : Nat) :
    ∃ y, ∃ b : Cycle F P, ∃ i' j' n,
      Segment (step (body a price reject ret (linked a price cross right) gap tail) D.sc D.u) x y n ∧
      n≤(2+installFee D.u.n)+debit a D fuel deg (PortZeroBill.log prior₀) b.ledger ∧
      y.pc=PortEpochRoute.land b.line i' j' (PortEpochRoute.inlet a price (prefixAt a price cross)) cross ∧
      Node a.tab D (orig.index 2) D.d (labels D) (start D) y (roster D)
        (normalized D.u) D.u.rows (ends (ordinary D.u ++ units D.u)) b i' j' ∧
      Good b.ledger (b.now D) ∧ Extends (PortZeroBill.log prior₀) b.ledger ∧
      size (PortZeroBill.log prior₀)<size b.ledger ∧ PortEpoch.Tied D b ∧
      Stock a.tab D (orig.index 2) (start D) y (roster D) b ∧ Lane D b (start D) := by
  obtain ⟨v,b,l,m,_,run,out,node,g,tied,stock,low,flag⟩ := leadBounded wide h
  have trueEdge : test v (.le 70 71) → PortEpochRoute.land b.line l m (nextPC a price) cross=cross := by
    intro e
    simp only [PortEpochRoute.land,flag.mp e,↓reduceIte]
  have falseEdge : ¬test v (.le 70 71) → PortEpochRoute.land b.line l m (nextPC a price) cross=nextPC a price := by
    intro e
    have p : b.desk.ancestorAt l=b.desk.ancestorAt m := Decidable.of_not_not (mt flag.mpr e)
    simp only [PortEpochRoute.land,p,↓reduceIte]
  obtain ⟨n,w,k⟩ := PortSplitPC.segment a price reject ret cross (nextPC a price)
    (PortOrderProgram.left a price) (PortEpochRoute.more a price (prefixAt a price cross) cross right)
    gap tail (.le 70 71) run (pc.trans (PortOrderProgram.entry a price).symm) _ trueEdge falseEdge
  rw [linkedEq] at w
  have fees:=entryPay a (c:=b) out.whole margin deg
  exact ⟨_,b,l,m,n,w,by omega,
    by rw [←nextEq];rfl,node.relocate wide _,g,out.grows,out.size,tied,stock.jump _,low⟩



theorem aboardBounded (a : Recipe .rect (2*K) (4*K+1)) (reject ret cross : Nat)
    (right gap tail : Program) (ht : D.header=header a.tab) (wide : 128≤header a.tab)
    (hc : allowance a≤fuel) (deg : Nat) (st : PortTracked.Start a.tab price D x) :
    ∃ (orig y : Ctrl F P) (prior : PortRosterBootPC.Ready a.tab price D orig)
      (b : Cycle F P) (l m n : Nat),
      Segment (step (body a price reject ret (linked a price cross right) gap tail)
        D.sc D.u) x y n ∧
      n ≤ PortResidual.period a fuel deg D.u.n+
        cost (spent D.u.n b.ledger) (tariff a fuel deg D.u.n) ∧
      y.pc=PortEpochRoute.land b.line l m (PortEpochRoute.inlet a price (prefixAt a price cross)) cross ∧
      Node a.tab D (orig.index 2) D.d (labels D) (start D) y (roster D)
        (normalized D.u) D.u.rows (ends (ordinary D.u ++ units D.u)) b l m ∧
      Good b.ledger (b.now D) ∧ Extends (PortZeroBill.log prior) b.ledger ∧
      size (PortZeroBill.log prior)<size b.ledger ∧ PortEpoch.Tied D b ∧
      Stock a.tab D (orig.index 2) (start D) y (roster D) b ∧ Lane D b (start D) := by
  have cap : PortStrips.threshold a≤fuel :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hc)
  have prim : PortPrimeTarget.threshold a.tab 16 ≤ fuel := Nat.le_trans (Nat.le_max_right _ _) cap
  have sendCap : PortScanTariff.price a.tab (82+16) ≤ fuel := Nat.le_trans (Nat.le_max_right _ _) prim
  have margin : minimum a≤fuel := Nat.le_trans (Nat.le_max_left _ _) cap
  obtain ⟨w,z,prior,trees,i,entry,cold,initial⟩ := PortLaneColdLaunch.enter a reject ret
    (PortOrderPanel.lead a price ++ suffixAt a price cross right) gap tail ht wide (Nat.le_refl _) deg st
  have init := PortZeroPC.relocate (PortZeroPC.jumped z (cursor a price)) initial wide
  obtain ⟨v,_,walk,lim,loc,δ,l,r,_,hit⟩ := PortOrderPanel.run a init wide reject ret
    (suffixAt a price cross right) gap tail rfl
  rw [routeEq] at entry walk
  obtain ⟨y,b,l,m,n,path,bound,pc,node,good,ext,larger,facts,stock,low⟩ :=
    entryBounded a price cross right reject ret gap tail hit wide loc margin deg
  have pay := Nat.le_trans (PortPrimeFee.pay a prior sendCap deg)
    (monotone (PortPrefix.avail _ _) (tariff a fuel deg D.u.n))
  have stepUp := PortPrefix.progress D.positive (PortZeroBill.saved prior).1 node.valid ext
  have dues := PortEpoch.booked stepUp.1 (tariff a fuel deg D.u.n)
  have room₀:=room a D.positive hc deg
  unfold debit at bound
  refine ⟨w,y,prior,b,l,m,_,join (join entry walk) path,?_,pc,node,good,ext,larger,facts,stock,low⟩
  omega

#print axioms aboardBounded
end Boot
end PortStrips

