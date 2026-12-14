import PortEpochFizzy
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PortEpoch.Later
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



variable {events : PortLedger.Record}

variable {p renewal : Program}

open PortChart.Exit.Chronicle (carried Cash)
open PortController (grand)
variable {label : Nat→Nat} {rank lag : Nat} {chron : PortLedger.Record}


open PortBufferStart (blank)
open PortSeat (Restocked)
open PortChart.Exit.Chronicle (reset Journal)
open PortChart.Exit.Compact (cut)
open FiveRoundsLedger (Family)


variable {M : FiveStore.Mat F}


variable {running : Active a.tab sc u} {pre₀ more₀ : Program}


open PortDispatchSteps (total)

theorem deepPrice (hn : 0<n) (hc : threshold a extra≤fuel) (deg : Nat) :
    1+setupFee a.tab n+5000*mass n≤cost (PortBufferStart.reserve n) (tariff a fuel deg n) := by
  have lim₀ : StencilPivotBuild.price a.tab+7000+extra≤fuel:=Nat.le_trans (Nat.le_max_right _ _) hc
  have lim : StencilPivotBuild.price a.tab+12907≤PortAdaptive.factor (total a fuel) deg n :=
    Nat.le_trans (show _≤total a fuel by unfold total;omega)
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))
  have z:0<physical n:=Nat.mul_pos (by decide) hn
  have q:0<mass n:=Nat.mul_pos z (Nat.mul_pos z (FiveBound.width_pos hn))
  have base : (physical n)^2*width n=mass n:=by rw [Nat.pow_two,Nat.mul_assoc];rfl
  have bound : PortSeat.fileFee n≤6800*mass n:=PortSeat.fileCost hn
  have e:=Nat.mul_le_mul_right (mass n) lim
  rw [Nat.add_mul] at e
  unfold tariff
  rw [PortFuel.scale]
  simp only [cost,Bill.price,PortBill.rent,PortBufferStart.reserve,Nat.zero_mul,Nat.add_zero,base]
  change 1+((StencilPivotBuild.price a.tab+1106)*mass n+PortSeat.fileFee n)+5000*mass n≤_
  rw [Nat.add_mul]
  omega


/-- The entry and in-epoch alternatives have different charges. In
particular, building the four tapes of a nonempty renewed chart is not
mistakenly paid as a constant-price zero event. -/
structure Deep (a : Recipe .rect (2*K) (4*K+1)) (price : Cmd) (reject ret : Nat)
    (middle gap tail : Program) (p : Program) (resume : Nat)
    (fuel deg extra : Nat) (running : Active a.tab sc u) : Prop where
  opening : ∀{x y : Ctrl F P} (c : Archive a.tab sc u x) {storage : Nat→Nat→List Nat},
      Cargo c →
      Restocked sc a.tab u c.bid c.base c.event (allocate a.tab u c.base c.event.board)
        c.path storage x y →
      y.pc=resume → 2≤c.deficit → carried u c.event.ledger →
      ∃ z j,Segment (step (body a price reject ret middle gap tail) sc u) y z j ∧
        j≤5000*mass u.n ∧ ∃s : Survey a.tab sc u (compactBlank u c.event c.path) z,
          running s ∧ Installed c s
  reaction : ∀{v x} (c : Survey a.tab sc u v x),running c→Pages c→Account u.n v→
    2≤c.deficit→FreshMove a price reject ret middle gap tail true p resume fuel deg extra running c

theorem Deep.begin (localMoves : Deep a price reject ret middle gap tail p resume fuel deg extra running)
    (legal : u.Legal) (wide : 128≤header a.tab) (hc : threshold a extra≤fuel)
    (site : PortReplayAt.Installed (body a price reject ret middle gap tail) (setup a.tab) onset resume)
    (c : Archive a.tab sc u x) (h : Primed onset c) (load : Loaded c)
    (deficit : 2≤c.deficit) :
    ∃ (M : FiveStore.Mat F), ∃ w y j, Account u.n w ∧ Extends (blank (P:=P) M) w ∧
      Segment (step (body a price reject ret middle gap tail) sc u) x y j ∧
      j≤cost (diff (tab u.n w) (spent u.n (blank (P:=P) M))) (tariff a fuel deg u.n) ∧
      ∃ s : Survey a.tab sc u w y, running s ∧ Installed c s := by
  obtain ⟨storage,re⟩:=load
  obtain ⟨pc,live⟩:=h.1 deficit
  obtain ⟨y,run,post⟩:=setupRun c live legal wide re
  obtain ⟨j,seg,cap⟩:=PortReplayAt.invoke site pc run
  obtain ⟨z,k,more₀,fees,now⟩:=localMoves.opening c live (post.next _) rfl deficit (h.2 deficit)
  let w := compactBlank u c.event c.path
  have old:=sameBook w
  have paid:=deepPrice (Nat.lt_of_lt_of_le legal.1 legal.2.1) hc deg
  refine ⟨(PortChart.Exit.Compact.next u c.event c.path).desk.shelf.M,w,z,_,
    compactAccount legal _ _,old,join seg more₀,?_,now⟩
  change _≤cost (diff (tab u.n w) (spent u.n w)) _
  rw [PortBufferStart.balance u.n old]
  omega

def deepPolicy (legal : u.Legal) (wide : 128≤header a.tab) (hc : threshold a extra≤fuel)
    (first : Census.Together a price reject ret middle gap tail false pre₀ more₀ resume)
    (stage : Census.Together a price reject ret middle gap tail true p more resume)
    (localMoves : Deep a price reject ret middle gap tail p resume fuel deg extra running) :
    FasterPolicy a price reject ret middle gap tail sc u fuel deg extra where
  allow := fun {_} c => Primed pre₀ c ∨ Primed p c
  active := running
  install c current ready pos := by
    rcases current with ok|ok
    · exact localMoves.begin legal wide hc first.ready c ok ready pos
    exact localMoves.begin legal wide hc stage.ready c ok ready pos
  react c v₀ pages account room := by
    cases localMoves.reaction c v₀ pages account room with
    | tick paid ext strict lead price₀ s ok pages same =>
      exact .inl ⟨_,_,_,paid,ext,lead,strict,price₀,s,ok,pages,same⟩
    | meet hit different hist lead lagged tags hooks loc =>
      obtain ⟨w,y,j,b,e,r,f,i,k,R,s,h,d,du,q,done⟩:=swapClean c hit different legal hc deg stage
        hist lead lagged tags hooks loc
      exact .inr ⟨_,w,y,j,b,e,r,f,i,k,R,s,h,d,du,.inr q,done⟩

#print axioms Deep.begin
#print axioms deepPolicy
end PortEpoch.Later

