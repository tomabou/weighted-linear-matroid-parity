import PortChartSignedRing

/-! A literal signed clock returns a physical branch word, the winning
descriptor reference where applicable, and the full signed shelf at the
new time. Bookkeeping does not relabel dormant or active block pointers. -/
namespace PortChart.Exit.SignedSweep
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open TensorBlocks (Table)
open StencilPort (header)
open ForestLine.Executable (Frontline Desk)
open PortRoster (Roster)
open PortScanArena (mark Arena)
open PortClip (Tags Live)
open PortRefresh (Plan)
open PortScrub (Sorted Surround Written)
open Sweeper (Pass Within Plays Cue deck order sweep Realized doneOnce)
open Sweeper.Driver (price)
open FiveStore (Store)
open BoardCalendar (History Log)
open PortCue (sweptBook)
open PortPivotBook (held)
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {t : Table} {x y z : Ctrl F P} {R : Nat}
  {f g : Frontline F P} {w : Books P} {s e : Store F} {r : Roster}
  {V : PortPrefix.Book F P} {d : PortLedger.Record} {l : Log F P}
  {ds : List Cue} {xs : List Nat}

open PortBatchArchive (Banks)
open PortEpoch (Survey Pages)
open PortPivot (Bid)
open ParityGuard (Closed)
open RoundState.Rotor (Ready Sheet)
variable {X : Sheet F P} {bid : Bid}

open PortOwnerView (View)
open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files (priceAt zeroCell)
open PortGauge.Trim.Yard.Files.Repair (Loaded Progress)
open PortShadow (Signed)
open PortSignedCap (beforeContact contactTime)
open ParityPrice (Lex)

variable {a₀ : Desk F P} {ms num past : Nat→Nat} {ds : Nat→Option Nat}
  {δ : Lex P} {D : Job F P}


open PortSeat (handle depot table Locator Locked)
open PortChart.Exit.Reopen (bud)
variable {routes : Nat→List Nat}

variable (p : Pulse t u R x y s r X a₀ ds num past δ)

include p
theorem Pulse.outcome (a : Ready sc u X) :
    PortGauge.Trim.Yard.Files.Repair.Ready t u R y s r (X.shift δ).book (a₀.bump δ) ds num past ∧
    PortShadow.Signed u.n R y (a₀.bump δ) (X.shift δ).book ∧
    (y.index 87=1 ↔ X.cap=some (δ+δ)) ∧ (y.index 87=0 ↔ X.cap≠some (δ+δ)) ∧
    ∀k, X.book.winner X.line.desk X.line.mark=some k →
      y.index (zeroCell R (PortBill.physical u.n))=priceAt (vault u.n R) num k ∧
      y.index (priceAt (vault u.n R) num k+2)=k := by
  obtain ⟨b,c,_,_,_,m,q⟩:=p.seen
  obtain ⟨f,sign,which,hot⟩:=p.view.advanced a.state.mounted.st.escrow.toNetwork q
  refine ⟨f,sign,?_,?_,hot⟩
  · rw [which,←m.branch]; split <;> rename_i hc <;> simp [hc]
  · unfold Ne;rw [which,←m.branch]; split <;> rename_i hc <;> simp [hc]

theorem Pulse.flags (h : Flags t u bid X.line x) : Flags t u bid (X.shift δ).line y := by
  obtain ⟨b,c,g,k,_,_,q⟩:=p.seen
  exact q.banks (k.banks g.ready.plan.arena (g.banks h))

theorem Pulse.saved (h : PortFreshBank.Stored t u x xs) : PortFreshBank.Stored t u y xs := by
  obtain ⟨b,c,g,k,_,_,q⟩:=p.seen
  exact q.saved (k.saved g.ready.plan.arena (g.saved h))

theorem Pulse.strips (h : PortStrips.Board t u R a₀ x) :
    PortStrips.Board t u R (a₀.bump δ) y := by
  obtain ⟨b,c,g,k,_,_,q⟩:=p.seen
  exact q.strips ((g.strips h).copy k.board)

theorem Pulse.locator (h : Locator x u.n R) : Locator y u.n R := by
  obtain ⟨b,c,g,k,_,_,q⟩:=p.seen
  have hz:=Nat.mul_le_mul_left (PortBill.physical u.n) g.ready.bank.space.nonzero
  rw [Nat.mul_comm (PortBill.physical u.n) 64] at hz
  exact q.locator ((g.locator h).transport fun i lo hi=>
    (k.parked i (.inr ⟨by unfold table at lo;omega,by unfold handle at hi;omega⟩)).1)

theorem Pulse.locked (h : Locked x u.n R X.book routes)
    (bounds : ∀k∈X.book.cs,bud X.book k<PortBill.physical u.n) :
    Locked y u.n R (X.shift δ).book routes := by
  obtain ⟨b,c,g,k,_,_,q⟩:=p.seen
  have hz:=Nat.mul_le_mul_left (PortBill.physical u.n) g.ready.bank.space.nonzero
  rw [Nat.mul_comm (PortBill.physical u.n) 64] at hz
  have old:=(g.locked h bounds).transfer (y:=c) bounds
    (fun i l h=>(k.parked i (.inr ⟨by unfold handle at l;omega,by unfold handle at h;omega⟩)).1)
    (fun i l h=>(k.parked i (.inr ⟨by unfold depot at l;omega,by unfold depot at h;omega⟩)).1)
  have z:=q.locked old bounds
  exact ⟨z.content,z.holds⟩

#print axioms Pulse.outcome
#print axioms Pulse.flags
#print axioms Pulse.saved
#print axioms Pulse.strips
#print axioms Pulse.locator
#print axioms Pulse.locked
end PortChart.Exit.SignedSweep
