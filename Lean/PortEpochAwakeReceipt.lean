import PortEpochAwakeRead
import PortEpochCleanFree
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PortEpoch.Physical.Reader.Dawn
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

open PortGauge.Trim.Yard (allocate)
open PortGauge.Trim.Yard.Ink (Dossier Dormant)
open PortGauge.Trim (Shadow)
open PortFreshBank (top)
open PortEpoch.Physical.Reader.Clean (Available stripe)
variable {onset : Program}

structure Offer (t : TensorBlocks.Table) (u : Input F P) (R : Nat) (x y : Ctrl F P)
    (h : Harvest F P) (s : FiveStore.Store F) (routes : Nat→List Nat) : Prop where
  frame : PortCopyFrame.Frame t u x y
  live : PortClip.Live t u s y
  arena : Arena t u R y
  slots : ∃ L,L.Perm h.walk ∧ Dossier true t u h R y L
  cash : Shadow y (allocate t u R h.board) h
  hooks : Hooks y u.n R h.ledger routes
  loc : Locator y u.n R

theorem Offer.jump (p : Offer t u R x y h s routes) (pc : Nat) :
    Offer t u R x (ParityRectRun.jump y pc) h s routes := by
  refine ⟨⟨p.frame.alloc,p.frame.keep,p.frame.result⟩,p.live,
    ⟨p.arena.above,p.arena.safe,p.arena.first,p.arena.last⟩,?_,p.cash,p.hooks,
    ⟨p.loc.route,p.loc.support⟩⟩
  obtain ⟨L,m,a⟩:=p.slots
  refine ⟨L,m,?_,⟨a.dormant.lo,a.dormant.hi,a.dormant.off,a.dormant.room⟩,
    a.order.copy (fun _ _ _=>rfl),a.old,a.ptr,a.data,a.len⟩
  obtain ⟨q,b,c⟩:=a.slots
  refine ⟨q,⟨?_,b.begin,b.finish,b.dest,b.separate,b.empty,b.slots⟩,
    ⟨c.limit,c.space,c.first,c.second,c.bits,c.valid⟩⟩
  have d:=b.deck
  refine ⟨d.p,d.d,d.finish,?_,d.apart,d.marks,d.roles,d.words⟩
  intro i e
  have v:=d.raw i e
  exact ⟨v.low,v.gap,v.price,v.markCell,v.marked,v.left,v.right⟩

theorem Offer.place (p : Offer t u R x y h s routes)
    (free : PortTwin.Vacant (FiveStore.eval s) h.board.newGates)
    (lo : control t u.n+17≤R) (pos : y.pc=addr onset) :
    Staged t u h s R true onset x y :=
  ⟨p.frame,p.live,pos,free,p.arena,lo,p.slots,p.cash⟩

theorem AcceptX.prepareRun (a : AcceptX t sc u R x h s rr routes f past d₀ ds)
    (wide : 128≤header t)
    (signed : Signed u.n R x d₀ h.ledger)
    (strips : Board t u R d₀ x)
    (valid : ∀k∈h.ledger.cs,k+h.front.desk.vacant<physical u.n/2)
    (off : Available t u R x h.ledger) :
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
  have active : Available t u R y h.ledger := by
    have a₁:=d.slots
    have a₂:=d.roster
    have a₃:=d.pool
    have a₄:=g.space.upper
    have l₀:=Nat.mul_le_mul_left (physical u.n) lo
    rw [Nat.mul_comm (physical u.n) 64] at l₀
    refine ⟨off.toDense.move ?_,?_⟩
    · intro i b₀ b₁
      unfold stripe at b₀ b₁
      exact (made.frame.same i (by omega) (by omega) (by omega) (by omega)).trans
        ((q.after g.space _ (by omega)).trans (p.ix _ (by omega)))
    exact (made.frame.same _ (by omega) (by omega) (by omega) (by omega)).trans
        ((keep _ (by omega) (by omega)).trans ((p.ix _ (by omega)).trans off.pointer))
  obtain ⟨L,perm,raw,len⟩ := made.selected
  refine ⟨y,((l.seq e).seq act).mono ?_,stay,made.ready.live,made.ready.plan.arena,
    ⟨L,perm,⟨_,stage.bank.1,stage.caps valid⟩,active.dormant (by unfold physical at lo;omega) _,made.board wide here,made.old,made.ptr,raw,len⟩,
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
end PortEpoch.Physical.Reader.Dawn
