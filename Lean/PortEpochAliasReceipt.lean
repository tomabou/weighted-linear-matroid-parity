import PortEpochAliasMade
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Actual cash + cap-pricing + two-arm read. Only the interpretation of
the owner/mark deck changes between virgin and signed epochs; the fixed
command and its debit are identical. -/
namespace PortEpoch.Physical.Reader
open Lean.Grind ParityCode ParityPrice ParityMachine
open PortChart hiding physical
open PortBill (physical)
open PeelArray (Block)
open PortChart.Exit (Harvest)
open ParityBud (ends)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P}
  {i j k r N n A B T R g q p : Nat} {L M : List Nat}

open PortChart.Replay (hop)
open PortController (grand)
open ForestLine.Executable (Desk)
open PortEpoch.Physical.Sparse
open PortArm (slot owner pointer Directory)
variable {a : Desk F P}

open PortChart.Exit (Books)
variable {w : Books P} {S U V J : Nat} {lst ks : List Nat}

open PortGauge.Trim.Yard.Files (Home rootCell links)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortScanArena (Arena mark)
open PortRefresh (Plan)
open PortScrub (atStep atRun Step)
open StencilPort (header)
open PortFreshBank (Space)
open PortChart.Replay (Untouched)
open PortRoster (Roster)
open ParityPriceDigits (count)
variable {h : Harvest F P} {t : TensorBlocks.Table} {rr : Roster}
  {f past : Nat→Nat} {s : FiveStore.Store F} {routes : Nat→List Nat} {storage : Nat→Nat→List Nat}

open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files.Repair (Authority)
open PortGauge.Trim.Yard.Files (priceAt masks)
open PortGauge.Reroll (control)


open PortChart.Exit (Library signedNotes indexWords)
open PortOwnerView (View)
variable {d₀ : Desk F P} {ds : Nat→Option Nat}

open PortGauge.Trim.Yard.Files (Stage zeroCell)
open PortGauge.Trim.Yard (roof)
open PortGauge.Trim.Yard.Files.Repair (Preserved rearm rearmFee)
open PortSeat (Hooks Locator)
open PortShadow (Only Signed base)
open PortChart.Exit.Reopen (bud)
open PortStrips (Board)
open PortGauge.Reroll (controlEq)

open PortGauge.Trim.Yard.Ink (Dormant)
open PortFreshBank (top)

theorem AcceptX.prepareRun (a : AcceptX t sc u R x h s rr routes f past d₀ ds)
    (wide : 128≤header t)
    (signed : Signed u.n R x d₀ h.ledger)
    (strips : Board t u R d₀ x)
    (valid : ∀k∈h.ledger.cs,k+h.front.desk.vacant<physical u.n/2)
    (off : ∀ v : Ctrl F P,Dormant false v h.ledger (roof u.n R) (physical u.n)
      h.front.desk.vacant (control t u.n)) :
    ∃ y,Runs sc u (prepare t) x y (fee u.n) ∧ Offer t u R x y h s routes := by
  have board:=boardVia a.view strips
  obtain ⟨v,l,p,cash⟩:=cashVia sc a.view a.ready.plan wide signed
  have b := a.reflect p
  obtain ⟨m,e,q,g,ready⟩:=b.ready.rearm sc wide
  obtain ⟨y,act,made⟩:=runVia (b.rearm q ready)
  have stage:=stageVia a.contact a.view (made.staged wide g)
  have lo:=g.space.nonzero
  have keep:=q.before g.space.upper lo
  have d:=zone ready.plan
  have ht:=d.lo
  have room:=d.room
  have start:=d.start
  have money:=d.page
  have floor:=d.large
  have slot (i : Nat) (left : header t≤i) (small : i<top t u)
      (inside : i<queueBase t u ∨ positions t u≤i) : y.index i=x.index i := by
    change _ ∨ queueBase t u+2*physical u.n≤i at inside
    exact (made.frame.same i (by omega) inside (by omega) (by omega)).trans
      ((keep i (by omega) (by omega)).trans (p.ix _ (by omega)))
  have early : header t+1<top t u := by
    have t₀:=d.roster
    have t₁:=d.pool
    omega
  have stay : PortCopyFrame.Frame t u x y :=
    ⟨Nat.le_of_eq (slot _ (by omega) early (by omega)).symm,fun i k u h=>slot i (by omega) u h,
      made.frame.res.trans (q.res.trans p.res)⟩
  have here : Board t u R h.front.desk m := by
    apply board.copy
    intro i l u
    unfold PortStrips.base at l
    unfold PortStrips.output at u
    exact (keep i (by omega) (by omega)).trans (p.ix i (by omega))
  obtain ⟨L,perm,raw,len⟩ := made.selected
  refine ⟨y,((l.seq e).seq act).mono ?_,stay,made.ready.live,made.ready.plan.arena,
    ⟨L,perm,⟨_,stage.bank.1,stage.caps valid⟩,off y,made.board wide here,made.old,made.ptr,raw,len⟩,
    ?_,made.hooks,made.loc⟩
  · have := Nat.le_mul_of_pos_left (physical u.n) (by omega : 0<physical u.n)
    unfold rearmFee fee
    have big:=Nat.mul_le_mul_left (physical u.n) lo
    rw [Nat.mul_comm (physical u.n) 64] at big
    omega
  intro i live
  change PortGauge.Cache.raw y (base u.n R) i=_
  have h₀ := cash i live
  unfold PortGauge.Cache.raw PortGauge.Deck.value at h₀ ⊢
  rw [made.frame.prices _ (by unfold base;omega),made.frame.prices _ (by unfold base;omega),q.val]
  exact h₀


#print axioms AcceptX.prepareRun
end PortEpoch.Physical.Reader
