import PortEpochSelectFrame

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

open PortGauge.Trim.Yard.Files (mirror)
open PortGauge.Trim.Yard.Files.Repair (Ready charged)
open PortSeat (handle depot table Locked Locator)
open PortChart.Exit.Reopen (bud)
open PortGauge.Reroll (control)
open PortEpoch.Physical.Reader.Clean (stripe)
variable {g : Awake t sc u V x}

theorem Frame.steady (m : Frame t u R x y) (pos : 0<u.n)
    (i : Nat) (lo : vault u.n R≤i) : y.index i=x.index i ∧ y.value i=x.value i := by
  have hi:=(PortGauge.Trim.Yard.facts pos).1
  have n:64≤physical u.n:=by unfold physical;omega
  unfold vault at lo
  exact ⟨m.keep i (by omega) (by unfold stop;omega) (by omega),
    m.vals i (by omega) (by omega)⟩

theorem Frame.file (m : Frame t u R x y) (wide : 128≤header t)
    (b : PortGauge.Trim.Yard.Files.Repair.Ready t u R x s r w d ds num past) : PortGauge.Trim.Yard.Files.Repair.Ready t u R y s r w d ds num past := by
  have q:=m.plan b.plan wide
  have pos:=Nat.lt_of_lt_of_le b.plan.space.legal.1 b.plan.space.legal.2
  have same:=m.steady pos
  have tags : Tagged (mark u.n R) (physical u.n) y ds:=by
    intro i l
    exact (m.keep _ (by unfold PortArm.Donor.bank mark;omega)
      (by unfold PortArm.Donor.bank mark stop;omega)
      (by unfold PortArm.Donor.bank mark queue;omega)).trans (b.tags i l)
  have fees : ∀k∈w.cs, PortGauge.Deck.value y (priceAt (vault u.n R) num k)=w.q k:=by
    intro k mk
    have a:=(b.bank.interval mk).1
    rw [←(b.bank.data k mk).fee, PortGauge.Deck.value,PortGauge.Deck.value,
      (same _ (by omega)).2,(same _ (by omega)).2]
  have n:=b.bank.space.nonzero
  have reg : ∀i,rootCell R (physical u.n)≤i→i≤rootCell R (physical u.n)+1→y.index i=x.index i:=by
    intro i l h
    unfold rootCell at l h
    exact m.keep _ (by omega) (by unfold stop;omega) (by unfold queue;omega)
  refine ⟨q,m.safe.buffer b.plan.arena b.live,tags,
    ⟨(reg _ (by omega) (by omega)).trans b.reg.base,
      (reg _ (by omega) (by omega)).trans b.reg.endAt⟩,
    charged b.bank.toHome ⟨rfl,fun _ _=>⟨rfl,rfl⟩⟩ (fun i l _=>(same i l).1) fees,
    b.bank.space,q.dir,b.bank.link,
    b.bank.keys.move (fun i l _=>(same _ (by unfold mirror at l;omega)).1)⟩

theorem small (g : Awake t sc u V x) (k : Nat) (m : k∈g.X.book.cs) :
    bud g.X.book k<physical u.n := by
  obtain ⟨r,c⟩:=g.ready.state.mounted.st.escrow.toNetwork.axes m
  unfold bud;split
  · exact g.axes c
  exact g.axes r

theorem Frame.locked (m : Frame t u g.R x y) : Locked y u.n g.R g.X.book g.X.routes:=by
  have b:=g.locked.transfer (y:=y) (small g)
    (fun i l _=>(m.steady g.strips.pos i (by unfold handle at l;omega)).1)
    (fun i l _=>(m.steady g.strips.pos i (by unfold depot at l;omega)).1)
  exact ⟨b.content,b.holds⟩

def resume (g : Awake t sc u V x) (wide : 128≤header t) (m : Frame t u g.R x y) :
    Awake t sc u V y where
  R:=g.R
  s:=g.s
  r:=g.r
  bid:=g.bid
  X:=g.X
  d:=g.d
  ds:=g.ds
  num:=g.num
  past:=g.past
  ready:=g.ready
  view:=g.view
  file:=m.file wide g.file
  signed:=m.signed g.file.plan g.signed
  loc:=g.loc.transport fun i lo _=>(m.steady g.strips.pos i (by unfold table at lo;omega)).1
  locked:=m.locked
  strips:=m.board g.strips
  flags:=m.flags g.file.plan.arena g.flags
  old:=g.old
  prior:=g.prior
  mirror:=g.mirror

theorem Frame.resources {E : PortLedger.Record} {label : Nat→Nat} {pts : List (BoardCalendar.Sample F P)}
    {l : BoardCalendar.Log F P} (m : Frame t u g.R x y) (wide : 128≤header t) (legal : u.Legal)
    (h : Resources g E label pts l xs) : Resources (resume g wide m) E label pts l xs := by
  have q:=m.safe.mask g.file.plan.arena
  have dim:=(m.safe.strong g.file.plan.arena.above).2.1.trans g.file.plan.space.dim
  have cold : Physical.Reader.Clean.Available t u g.R y g.X.book:=by
    refine ⟨h.cold.toDense.move (fun i lo _=>(m.steady g.strips.pos i (by unfold stripe at lo;omega)).1),?_⟩
    have area:=h.area
    have b:=PortGauge.Reroll.controlFloor t u.n
    have low:=PortGauge.Reroll.orderBound legal t
    have pos:=g.strips.pos
    have hi:64≤physical u.n:=by unfold physical;omega
    by_cases les:PortGauge.Reroll.control t u.n+17<g.R
    · exact (m.safe.idx _ (by have :=PortGauge.Deck.span t u.n;unfold PortGauge.Reroll.control;omega) (by omega) (.inl les)).trans h.cold.pointer
    exact (m.keep _ (by omega) (by unfold output;omega)
      (by unfold queue;omega)).trans h.cold.pointer
  have d:=h.paid
  exact ⟨⟨⟨d.active,d.cash,d.jrn,d.tail,d.same,d.re,d.cov,d.uniform⟩,d.reserve⟩,
    q.loaded h.stock dim,h.zero,h.slotted,h.present,h.claims,h.area,m.safe.res.trans h.empty,cold,h.limit⟩
#print axioms Frame.resources
end PortEpoch.Later.Selection

