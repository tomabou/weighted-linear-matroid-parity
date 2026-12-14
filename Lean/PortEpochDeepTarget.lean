import PortEpochSettled
import PortEpochDeep
import PortEpochFirstTarget
import PortEpochFixedTarget
import PortEpochTwinWire
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PortEpoch.Physical.Fixed
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical Word
open PortBill (physical cost ceiling resetLimit)
open PortPrefix (Certified Extends Book spent diff size tab)

open PortTracked (body front back)
open PortController (step join)
open PortResidual (period tariff monotone)
open PortDispatchLedger (kernel)

open RollKernel (Recipe)
open TensorBlocks (Table)
open FiveBound (width)
open StencilPort (header)
open PortGauge.Trim (dualSupplement squareFee passFee)

set_option maxHeartbeats 2800000
set_option maxRecDepth 7500
set_option linter.unusedSectionVars false
variable {K fuel deg n extra reject ret : Nat} {a : Recipe .rect (2*K) (4*K+1)}

open PhaseMachine (Bill)
open PortBill (invoice visits)
open PortPrefix (sum_more resets_more)
open FiveStoreBudget (adds)
open FiveScanCost (total)
open FiveIndexCost (paths)
open ParityPrice (Lex)
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {v w : Book F P} {m : Nat}
  {D : Job F P} {x y z : Ctrl F P} {price : Cmd} {middle right gap tail : Program}
  {cross C : Nat}

open PortGauge.Trim (Shadow)
open PortGauge.Trim.Yard (allocate)
open PortGauge.Trim.Yard.Ink (Site Dossier)
open PortGauge.Reroll (control)
open PortChart.Exit (Harvest)
open PortBill (lines)
open PortScanArena (Arena)
open PortWalkPath (Prepared)
open PortCopyWalk (finalBook)
open PortTrace (Schedule)
open FiveStore (Store eval)
open PortPivot (Bid)
open PortRoster (Roster)
open PortStrips (linked Found)
open PortAtlas (Cycle)
open BoardCalendar (Log)
open ParityDefect (defect)
variable {h : Harvest F P} {d : Bid} {s : Store F} {r : Roster}
  {q : Log F P} {pool xs : List Nat} {R resume i j : Nat} {copy : Bool} {onset more : Program}
  {routes : Nat→List Nat} {b : Cycle F P}

open PortChart.Exit (graph Roots SignedDiary)
open PortChart.Exit.Reopen.Gauge.Mixed (Folios)
open PortPivot (phase2)
variable {t : Table} {orig : Ctrl F P} {prior : PortRosterBootPC.Ready t price D orig}
   {notes : Nat→List Nat}

open PortGauge.Trim.Yard (vault)
open PortChart.Exit (indexWords)
open PortChart.PriceBank (program)
open PortEpoch.Later (Policy)
variable {pre₀ full : Program} {no elapsed : Nat}


open PortChart.Exit.Chronicle (carried)
open PortEpoch.Later (Active Local Primed transaction)
variable {p : Program} {running : Active a.tab D.sc D.u}

variable {second more₂ : Program}
theorem settleDeep (wide : 128≤header a.tab) (hc : threshold a extra≤fuel)
    (stage : Census.Together a price reject ret middle gap tail false p more resume)
    (stage₂ : Census.Together a price reject ret middle gap tail true second more₂ resume)
    (r₀ : Receipt a price D cross (Later.inflate a fuel) deg x elapsed)
    (live : carried D.u r₀.cycle.purse)
    (sel : Segment (step (body a price reject ret middle gap tail) D.sc D.u) x y i)
    (paid : i+331*mass D.u.n≤extra*mass D.u.n)
    (input : Staged a.tab D.u r₀.event r₀.store r₀.base false
      (transaction a price reject ret middle gap p resume) x y)
    (hooks : PortSeat.Hooks y D.u.n r₀.base r₀.cycle.purse r₀.routes)
    (loc : PortSeat.Locator y D.u.n r₀.base)
    (later : Later.Deep a price reject ret middle gap tail second resume fuel deg extra running) :
    ∃ e : Engine a price reject ret middle gap tail D.sc D.u (Later.inflate a fuel) deg extra,
      e.inside (D.u.m-4) r₀.cycle.ledger x := by
  have pr:=r₀.reload.restart
  have age : left r₀.event D.u r₀.routes+4=D.u.m:=r₀.history.remainder r₀.seen
  have old:=r₀.history.unused r₀.seen
  obtain ⟨room,d,tags⟩:=registered D.legal pr.contact live (input.ready old)
  have before:=Account.ofCertified D.legal.1 D.legal.2.1 r₀.seen.toNode.valid
  obtain ⟨w,z,j,actual,ext,_,last,pay,real,saved⟩:=
    finishMarked D.legal (Nat.le_trans hc (Later.bigger a fuel)) deg stage pr before room tags hooks loc
  obtain ⟨z₀,k,s,dual,cargo,pc,endRun,fee⟩:=Later.tested pr D.legal (Census.switchPlaced stage) real saved
  let c : Archive a.tab D.sc D.u z₀:=⟨r₀.event,D.d,r₀.routes,r₀.base,s,pr,dual⟩
  have m : Primed p c:=by
    refine ⟨?_,fun _=>live⟩
    intro high
    change 2≤left r₀.event D.u r₀.routes at high
    rw [if_neg (by omega)] at pc
    exact ⟨pc,cargo.region,cargo.arena,cargo.pin,cargo.log,cargo.hooks,cargo.locate,cargo.bound⟩
  let e := (Later.deepPolicy D.legal wide hc stage stage₂ later).engine D.legal
  have bound : e.boundary (D.u.m-4) z₀:=by
    refine ⟨c,.inl m,⟨r₀.storage,r₀.reload⟩,?_,?_⟩
    · change left r₀.event D.u r₀.routes=D.u.m-4
      omega
    intro small
    rw [if_pos (by omega)] at pc
    exact pc
  have cost₀:=Later.savedFee (fuel:=Later.inflate a fuel) (deg:=deg) a
    (Nat.lt_of_lt_of_le D.legal.1 D.legal.2.1) paid
  have le:=monotone (PortPrefix.last (a:=spent D.u.n r₀.cycle.ledger) (PortPrefix.below D.u.n w))
    (tariff a (Later.inflate a fuel) deg D.u.n)
  exact ⟨e.extend actual ext (join (join sel last) endRun) (by omega) bound,.inr ⟨rfl,rfl,rfl⟩⟩

#print axioms settleDeep
end PortEpoch.Physical.Fixed




namespace PortEpoch.Physical.Fixed
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical Word
open PortBill (physical cost ceiling resetLimit)
open PortPrefix (Certified Extends Book spent diff size tab)

open PortTracked (body front back)
open PortController (step join)
open PortResidual (period tariff monotone)
open PortDispatchLedger (kernel)

open RollKernel (Recipe)
open TensorBlocks (Table)
open FiveBound (width)
open StencilPort (header)
open PortGauge.Trim (dualSupplement squareFee passFee)

set_option maxHeartbeats 2800000
set_option maxRecDepth 7500
set_option linter.unusedSectionVars false
variable {K fuel deg n extra reject ret : Nat} {a : Recipe .rect (2*K) (4*K+1)}

open PhaseMachine (Bill)
open PortBill (invoice visits)
open PortPrefix (sum_more resets_more)
open FiveStoreBudget (adds)
open FiveScanCost (total)
open FiveIndexCost (paths)
open ParityPrice (Lex)
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {v w : Book F P} {m : Nat}
  {D : Job F P} {x y z : Ctrl F P} {price : Cmd} {middle right gap tail : Program}
  {cross C : Nat}

open PortGauge.Trim (Shadow)
open PortGauge.Trim.Yard (allocate)
open PortGauge.Trim.Yard.Ink (Site Dossier)
open PortGauge.Reroll (control)
open PortChart.Exit (Harvest)
open PortBill (lines)
open PortScanArena (Arena)
open PortWalkPath (Prepared)
open PortCopyWalk (finalBook)
open PortTrace (Schedule)
open FiveStore (Store eval)
open PortPivot (Bid)
open PortRoster (Roster)
open PortStrips (linked Found)
open PortAtlas (Cycle)
open BoardCalendar (Log)
open ParityDefect (defect)
variable {h : Harvest F P} {d : Bid} {s : Store F} {r : Roster}
  {q : Log F P} {pool xs : List Nat} {R resume i j : Nat} {copy : Bool} {onset more : Program}
  {routes : Nat→List Nat} {b : Cycle F P}

open PortChart.Exit (graph Roots SignedDiary)
open PortChart.Exit.Reopen.Gauge.Mixed (Folios)
open PortPivot (phase2)
variable {t : Table} {orig : Ctrl F P} {prior : PortRosterBootPC.Ready t price D orig}
   {notes : Nat→List Nat}

open PortGauge.Trim.Yard (vault)
open PortChart.Exit (indexWords)
open PortChart.PriceBank (program)
open PortEpoch.Later (Policy)
variable {pre₀ full : Program} {no elapsed : Nat}


open PortStrips.Boot (allowance crossing)
open PortReplayAt (Installed invoke)
open PortEpoch.Physical.Reader (prepare)
variable {entry : Program}

def FutureDeep (a : Recipe .rect (2*K) (4*K+1)) (price : Cmd)
    (reject ret : Nat) (middle gap tail : Program) (fuel deg extra : Nat) (pre₀ : Program) (no : Nat) :=
  ∀ (F P : Type) [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    (D : Job F P) (x : Ctrl F P), D.reserve=RollRoute.reserve a.tab →
    D.header=header a.tab → PortTracked.Start a.tab price D x →
    Reached (body a price reject ret middle gap tail) D.sc D.u x →
    ∃ running : Later.Active a.tab D.sc D.u,
      Later.Deep a price reject ret middle gap tail pre₀ no fuel deg extra running

variable {second more₂ : Program}

theorem solveDeep (wide : 128≤header a.tab) (pass : UniformPrice price C) (hc : threshold a extra≤fuel)
    (site : Census.Together a price reject ret middle gap tail false pre₀ more no)
    (site₂ : Census.Together a price reject ret middle gap tail true second more₂ no)
    (middleEq : middle=assembled a price entry right)
    (allow : allowance a≤fuel) (room : 5532≤extra)
    (wire : Wired a price reject ret entry right gap tail pre₀ no)
    (impl : FutureDeep a price reject ret middle gap tail fuel deg extra second no)
    (sc : Scalars P) (legal : u.Legal) (even : u.m%2=0) (big : 4≤u.m) :
    ∃ i j o, ParitySquare.Walk (step (body a price reject ret middle gap tail)
      sc u) u.start (j+i) o ∧ u.right o ∧
      i ≤ (C+3220)*(u.m*(64*u.n)*(64*u.n)) ∧
      j ≤ u.m*period a (Later.inflate a fuel) deg u.n+3*(u.m/2)+5*u.g+3 := by
  obtain ⟨suffix,eq⟩ := PortTracked.first a price reject ret middle gap tail
  obtain ⟨_,h,y,i,p,lim,pc,b⟩ := fullTracked a.tab price C suffix sc legal even big pass
  unfold PortTracked.debit at eq
  rw [←eq] at p
  let D := fromResume a.tab h legal even
  have st : PortTracked.Start a.tab price D y := PortTracked.start rfl pc b
  have priceMore := Later.bigger a fuel
  obtain ⟨running,later⟩ := impl F P D y rfl rfl st ⟨i,p⟩
  subst middle
  obtain ⟨z,j,past,receipt,q,_,live,path,fee,coded,hooks,loc⟩ :=
    startPrepared (D:=D) rfl wide (Nat.le_trans allow priceMore) room wire st ⟨i,p⟩ deg
  obtain ⟨inside,go⟩ := settleDeep wide hc site site₂ receipt live path fee coded hooks loc later
  have ok := Account.ofCertified legal.1 legal.2.1 receipt.seen.toNode.valid
  obtain ⟨k,o,w,correct,money⟩ := Engine.finish legal even big (Nat.le_trans hc priceMore) inside ok past.trace receipt.paid go
  exact ⟨i,k,o,chain p w,correct,lim,money⟩


#print axioms solveDeep
end PortEpoch.Physical.Fixed



namespace PortEpoch.Physical.Fixed
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical Word
open PortBill (physical cost ceiling resetLimit)
open PortPrefix (Certified Extends Book spent diff size tab)

open PortTracked (body front back)
open PortController (step join)
open PortResidual (period tariff monotone)
open PortDispatchLedger (kernel)

open RollKernel (Recipe)
open TensorBlocks (Table)
open FiveBound (width)
open StencilPort (header)
open PortGauge.Trim (dualSupplement squareFee passFee)

set_option maxHeartbeats 2800000
set_option maxRecDepth 7500
set_option linter.unusedSectionVars false
variable {K fuel deg n extra reject ret : Nat} {a : Recipe .rect (2*K) (4*K+1)}

open PhaseMachine (Bill)
open PortBill (invoice visits)
open PortPrefix (sum_more resets_more)
open FiveStoreBudget (adds)
open FiveScanCost (total)
open FiveIndexCost (paths)
open ParityPrice (Lex)
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {v w : Book F P} {m : Nat}
  {D : Job F P} {x y z : Ctrl F P} {price : Cmd} {middle right gap tail : Program}
  {cross C : Nat}

open PortGauge.Trim (Shadow)
open PortGauge.Trim.Yard (allocate)
open PortGauge.Trim.Yard.Ink (Site Dossier)
open PortGauge.Reroll (control)
open PortChart.Exit (Harvest)
open PortBill (lines)
open PortScanArena (Arena)
open PortWalkPath (Prepared)
open PortCopyWalk (finalBook)
open PortTrace (Schedule)
open FiveStore (Store eval)
open PortPivot (Bid)
open PortRoster (Roster)
open PortStrips (linked Found)
open PortAtlas (Cycle)
open BoardCalendar (Log)
open ParityDefect (defect)
variable {h : Harvest F P} {d : Bid} {s : Store F} {r : Roster}
  {q : Log F P} {pool xs : List Nat} {R resume i j : Nat} {copy : Bool} {onset more : Program}
  {routes : Nat→List Nat} {b : Cycle F P}

open PortChart.Exit (graph Roots SignedDiary)
open PortChart.Exit.Reopen.Gauge.Mixed (Folios)
open PortPivot (phase2)
variable {t : Table} {orig : Ctrl F P} {prior : PortRosterBootPC.Ready t price D orig}
   {notes : Nat→List Nat}

open PortGauge.Trim.Yard (vault)
open PortChart.Exit (indexWords)
open PortChart.PriceBank (program)
open PortEpoch.Later (Policy)
variable {pre₀ full : Program} {no elapsed : Nat}


open PortStrips.Boot (allowance crossing)
open PortReplayAt (invoke)
open PortEpoch.Physical.Reader (prepare)
variable {entry : Program}


open PortReplayAt (place)
variable {start : Program}


variable {second more₂ : Program}

theorem precisionDeep (wide : 128≤header a.tab) (hk : 0<K) (pass : UniformPrice price C) (hc : threshold a extra≤fuel)
    (site : Census.Together a price reject ret middle gap tail false pre₀ more no)
    (site₂ : Census.Together a price reject ret middle gap tail true second more₂ no)
    (middleEq : middle=assembled a price entry right)
    (allow : allowance a≤fuel) (room : 5532≤extra)
    (wire : Wired a price reject ret entry right gap tail pre₀ no)
    (next : FutureDeep a price reject ret middle gap tail fuel deg extra second no) :
    ∃ A : Nat, 0<A ∧
      ∀ (F P : Type) [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
        [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
        (sc : Scalars P) (u : Input F P), u.Legal →
        FiveMachine.Solved (PortController.program
          (body a price reject ret middle gap tail)) K A sc u := by
  obtain ⟨A,_,bound⟩ := PortWeightedCost.exponent a hk C (Later.inflate a fuel) deg
  refine ⟨2*(A+220),by omega,?_⟩
  intro F P _ _ _ _ _ _ _ _ _ _ sc u legal
  by_cases easy : u.m%2=1 ∨ u.m=2
  · obtain ⟨suffix,eq⟩ := PortTracked.first a price reject ret middle gap tail
    rw [eq]
    exact startSmall a.tab (PortTracked.debit a.tab price) suffix sc K A legal easy
  obtain ⟨i,j,o,w,right,lead,last⟩ :=
    solveDeep wide pass hc site site₂ middleEq allow room wire next sc legal (by omega) (by have := legal.1;omega)
  have time := bound u.m u.n u.g i j legal.1 legal.2.1 (by unfold Input.n;omega) lead last
  exact ⟨_,_,FiveMachine.run_iff.mpr ⟨w,Nat.le_refl _⟩,right,
    Nat.le_trans time (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega : A≤2*(A+220))) _))⟩




def FollowingDeep (a : Recipe .rect (2*K) (4*K+1)) (reject ret : Nat)
    (right gap start more₀ more₁ : Program) (no fuel deg extra : Nat) : Prop :=
  let e := landing a program reject ret right gap start
  let m := assembled a program e right
  ∀ tail p₀ p₁ suffix, Census.Together a program reject ret m gap tail false p₀ (more₀++suffix) no →
    Census.Together a program reject ret m gap tail true p₁ more₁ no →
    Wired a program reject ret e right gap tail p₀ no →
    FutureDeep a program reject ret m gap tail fuel deg extra p₁ no

theorem nextDeep (impl : ∀ k, 0<k → ∃ (a : Recipe .rect (2*k) (4*k+1)) (reject ret : Nat)
    (right gap start more₀ more₁ : Program) (no fuel deg extra : Nat),
      128≤header a.tab ∧ threshold a extra≤fuel ∧ allowance a≤fuel ∧ 5532≤extra ∧
      FollowingDeep a reject ret right gap start more₀ more₁ no fuel deg extra) : FiveMachine.Goal := by
  intro k hk
  obtain ⟨a,r,t,b,g,f,m₀,m₁,n,c,d,X,wide,cap,first,extra,localRun⟩ := impl k hk
  obtain ⟨tail,p₀,p₁,suffix,q,v,wire⟩ := twins a program r t b g f m₀ m₁ n
  obtain ⟨A,pos,solved⟩ := precisionDeep wide hk PriceBank.uniform cap q v rfl first extra wire
    (localRun tail p₀ p₁ suffix q v wire)
  exact ⟨_,A,pos,fun F P _ _ _ _ _ _ _ _ _ _ sc u legal _ => solved F P sc u legal⟩

#print axioms nextDeep
end PortEpoch.Physical.Fixed




