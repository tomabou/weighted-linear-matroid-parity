import PortEpochReflect
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Real preinstall block: reflect signed prices, re-arm all live cap
records, then read signed support words and expand the selected tape.
Inactive controls are reconstructed as zero in the first epoch. -/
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

open PortChart.Exit (Library signedNotes indexWords)
open PortGauge.Reroll (control)

open PortSeat (Locked handle depot)
open PortShadow (Signed)
open PortStrips (Board)
open PortGauge.Reroll (controlEq)
open PortChart.Exit.Reopen (bud)


open PortGauge.Trim.Yard.Files (Stage zeroCell)
open PortGauge.Trim.Yard (vault roof)
open PortGauge.Trim.Yard.Files.Repair (Preserved)
open PortSeat (Hooks Locator)
open PortChart.Exit.Chronicle (carried)


open PortShadow (Only base)
open PortGauge.Trim.Yard.Files.Repair (rearm rearmFee)
open PortGauge.Trim.Yard (allocate)
open PortGauge.Trim.Yard.Ink (Dossier Dormant)
open PortGauge.Trim (Shadow)
open PortFreshBank (top)
open PortScanArena (Arena)
open ParityRectRun (jump)

def prepare (t : TensorBlocks.Table) := (PortShadow.cash t ;;ₚ rearm t) ;;ₚ readWalk t
def fee (n : Nat) := 5200*(physical n*physical n)

structure Offer (t : TensorBlocks.Table) (u : Input F P) (R : Nat) (x y : Ctrl F P)
    (h : Harvest F P) (s : FiveStore.Store F) (routes : Nat→List Nat) : Prop where
  frame : PortCopyFrame.Frame t u x y
  live : PortClip.Live t u s y
  arena : Arena t u R y
  slots : ∃ L,L.Perm h.walk ∧ Dossier false t u h R y L
  cash : Shadow y (allocate t u R h.board) h
  hooks : Hooks y u.n R h.ledger routes
  loc : Locator y u.n R

theorem Accept.rearm (a : Accept t sc u R x h s rr routes f past)
    (q : Preserved x y R (vault u.n R) (physical u.n) h.ledger.cs.length)
    (ready : Valid t u R y s rr h.ledger h.front.desk h.front.mark f past) :
    Accept t sc u R y h s rr routes f past := by
  have sp := a.ready.bank.space
  have bound : ∀k∈h.ledger.cs,bud h.ledger k<physical u.n :=
    fun k m=>a.ready.plan.bound _ (PortGrowth.donor a.contact.phase.base.escrow.layout (i:=k) m)
  have keep:=q.before sp.upper sp.nonzero
  refine ⟨a.contact,a.busy,a.archive,ready,q.hooks sp a.hooks bound,q.locator sp a.loc,?_⟩
  have := sp.nonzero
  rw [keep 106 (by decide) (by omega),keep 107 (by decide) (by omega),a.win]


theorem Accept.prepareRun (a : Accept t sc u R x h s rr routes f past)
    (wide : 128≤header t)
    (signed : Signed u.n R x h.front.desk h.ledger)
    (board : Board t u R h.front.desk x)
    (valid : ∀k∈h.ledger.cs,k+h.front.desk.vacant<physical u.n/2)
    (off : ∀ v : Ctrl F P,Dormant false v h.ledger (roof u.n R) (physical u.n)
      h.front.desk.vacant (control t u.n)) :
    ∃ y,Runs sc u (prepare t) x y (fee u.n) ∧ Offer t u R x y h s routes := by
  obtain ⟨v,l,p,cash⟩:=PortShadow.cashHarvest sc h a.ready.plan wide signed
  have b := a.reflect p
  obtain ⟨m,e,q,g,ready⟩:=b.ready.rearm sc wide
  obtain ⟨y,act,made⟩:=run (b.rearm q ready)
  have stage:=made.staged wide g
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

#print axioms Accept.prepareRun
end PortEpoch.Physical.Reader

