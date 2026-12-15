import WordSenderEdits
import WordPriceRun
import WordCoupon
import WordOrbit
import PortChartRoundEvent
namespace WordRelative
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ForestLine.Executable BoardCalendar PortPivot BoardWalk PortChart.Exit
open PortChart.Exit.RoundState PortChart.Exit.RoundState.Rotor
open ParityDefect (single)
open RebuildMove (bud tip)
open ForestLine.Executable.Desk (Response)

set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {s z : Frontline F P} {w : Books P}
  {l : Log F P} {δ : Lex P} {xs : Legs}
  {r p t d i j k : Nat} {pool : Nat→Roster} {mark : Nat→Option Nat} {kids : List Nat}
  {routes : Nat→List Nat} {c : Cutout} {memo : Diary}
  {q : Tiles} {b : RebuildLive.State F (Lex P)} {m : k∈b.w.keys}
open Station (splitKey splitPool father dictionary remarks occupied forgetKey)
open BoardCalendar (orient itinerary)

open ParityPriceRead ParityRoute
open PortController (grand)
variable {storage : Nat→Nat→List Nat} {old : RoundState sc u s w routes storage}
  {ls : List Nat} {f g : Nat→Int} {X Y : Lex P}


open PortController SinglePortStart PortChart PortEvent ParityMachine ParityRectRun
open ParityPriceDigits (count)
open Chronicle WordOrbit

open Reopen Reopen.Gauge Reopen.Gauge.Mixed
variable {T : TensorBlocks.Table} {x y : Sheet F P} {D E : PortLedger.Record}
    {go : Rotor.Ready sc u x} {bill : Bill} {n : Nat}
    {c0 : Rotor.Cursor sc u} {inv : List (WordOrbit.Invoice F P)}
namespace Signed


open WordSize ParityPricePlain ParityGrowth
variable (a : RoundInvariant sc u s w routes storage)
variable {W : Nat}



open Heritage
open ParityConnectGate (Below)

variable (v : Rest sc u s w)
include v
theorem Rest.latchTurn (h : Turnstile sc u s w)
    (fresh : s.desk.shelf.Fresh (s.desk.tag c t d)) (plan : s.desk.s.Plan c t d)
    (stem : s.desk.s.before c=some r) :
    Rest sc u (latch s c t d) (w.folder s.desk c t d) := by
  have realAxisT (i) (m:i∈ends (PortChart.Exit.graph u)) : i∈s.desk.shelf.axes :=
    ((h.table.part.append_right (ends w.ds)).trans h.escrow.layout.order.symm).mem_iff.mp
      (List.mem_append_left _ m)
  have pay := Reprice.folder (w:=w) (fun i m=>realAxisT _ m) fresh
  have old (i : Nat) (ax : i∈s.desk.shelf.axes)
      (off : (s.desk.clip c t d).s.g.role i=.idle) :
      s.desk.s.g.role i=.idle ∧
      (latch s c t d).mark ((s.desk.clip c t d).s.g.block i)=s.mark (s.desk.s.g.block i) := by
    have skip : ¬s.desk.s.activeKey c (s.desk.s.g.block i) := by
      intro on
      simp only [Desk.clip,Book.fold,ite_eq_left on] at off
      split at off
      · contradiction
      split at off <;> contradiction
    have q := Band.untouched (mark:=s.mark) fresh plan ax skip
    rw [q.1]
    exact ⟨q.2.1.symm.trans off,q.2.2.2.2.2⟩
  constructor
  · intro i mi tag z
    obtain ⟨idle,name⟩ := old i (realAxisT _ mi) z
    have a := v.real _ mi (name.symm.trans tag) idle
    rcases pay.real _ mi with eq|eq
    · rw [eq];exact a
    rw [eq];exact a.neg
  · intro k mk tag z
    rcases pay.face _ mk with eq|⟨m,eq⟩
    · rw [eq];exact Tiny.zero _ _ (by decide)
    have ax : w.stalk k∈s.desk.shelf.axes := by
      unfold Books.stalk
      split <;> first | exact (h.escrow.axes m).1 | exact (h.escrow.axes m).2
    rw [(w.pushOld stem t d m).2.2] at tag z
    obtain ⟨idle,name⟩ := old _ ax z
    rw [eq];exact v.face _ m (name.symm.trans tag) idle
  intro k j tag z
  change Response.fuse.next s.desk c d s.mark k=some j at tag
  by_cases same : k=s.desk.s.tipKey c
  · subst k
    rw [Band.put stem] at tag
    have eq := Option.some.inj tag
    subst j
    simp [latch,Desk.clip,Book.fold,stem]
  have miss : ¬s.desk.s.activeKey c k := by
    intro on
    simp [Response.next,same,on] at tag
  rw [Band.retained plan miss] at tag
  obtain ⟨ax,key,_⟩ := h.escrow.marks _ _ tag
  have q := Band.untouched (mark:=s.mark) fresh plan ax (key.symm ▸ miss)
  exact q.2.2.2.2.1.mpr (v.watch k j tag (q.2.1.symm.trans z))


/-- These two internal prices are stable even at the final tick before
a Schur opening. They need not be exposed at that tick. -/
structure Hidden (sc : Scalars P) (u : Input F P) (s : Frontline F P) (w : Books P) : Prop where
  real : ∀ i∈ends (PortChart.Exit.graph u),∀d,s.mark (s.desk.s.g.block i)=some d →
    Tiny sc u 4 (w.p i)
  face : ∀ k∈w.cs,s.mark (s.desk.s.g.block (w.stalk k))≠some (w.stalk k) →
    Tiny sc u 8 (w.q k)

omit v in
theorem Hidden.shift (a : RoundInvariant sc u s w routes storage) (δ : Lex P) :
    Hidden sc u (s.shift δ) (w.tick s.desk s.mark δ) := by
  have st := a.mounted.st
  constructor
  · intro i mi d mk
    change s.mark (s.desk.s.g.block i)=some d at mk
    have ne := Gauge.Signed.realNotMarked st mk mi
    change Tiny sc u 4 (w.p i+PortChart.Exit.velocity s.desk s.mark δ i)
    rw [PortChart.Exit.velocity,mk];dsimp only
    rw [ite_eq_right ne,show w.p i+0=w.p i by grind]
    exact coveredReal a mi mk
  intro k mk no
  change s.mark (s.desk.s.g.block (w.stalk k))≠some (w.stalk k) at no
  obtain ⟨d,tag⟩ := st.ports.cover _ mk
  have nd : w.stalk k≠d := fun e=>no (by rw [(stalkSide a mk).2,tag,e])
  have off := (st.escrow.marks _ _ tag).2.2 k mk
  have diff := (st.escrow.own k mk k mk).mpr rfl
  have nr : (w.link k).1≠d ∧ (w.link k).2≠d := by
    unfold Books.stalk at nd
    split at nd <;> grind
  change Tiny sc u 8 (w.q k+(_+_))
  simp only [PortChart.Exit.velocity,←st.escrow.inner _ mk,tag,ite_eq_right nr.1,ite_eq_right nr.2]
  rw [show w.q k+(0+0)=w.q k by grind]
  exact buried a mk no

end Signed
end WordRelative
namespace PortChart.Exit.Station
open WordRelative.Signed
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
  RebuildGeometry RebuildLive RebuildRetire RebuildBorder RebuildGraftDual
  RebuildMachine RebuildBorderShape RebuildRep BoardCalendar ParityBR ParitySenderCuts BoardWalk
open RebuildMove (bud tip)
open ForestLine (Touch)
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {s : Frontline F P} {w : Books P}
  {i j k g r e p t d : Nat} {l : Log F P} {a : Diary} {L : List Nat}
  (h : Station sc u s w) (mk : k∈w.cs) (pay : w.falling s.desk s.mark k = true)
local notation "D" => (bud h.board.w k)
local notation "T" => (tip h.board.w k)
local notation "A" => s.desk.s
local notation "Y" => (s.desk.s.entry D)
local notation "W" => (w.wires s.desk)
variable {key mate : Nat → Nat} {pool : Nat → Roster}
variable {δ : Lex P} {q : Tiles} {graph0 : ParityBR.Graph Nat} {xs : Legs}
  {children : Nat→Bool}
  (same : (l.tick δ).desk=s.desk)
  (u0 : Calibration l h.board k r g mk sc δ) (lay : Inside q graph0 h.board k g)
  (run : Thread (l.before h.board δ) h.board k g r mk sc δ q pool e p xs)
local notation "Z" => (l.openArm h.board k mk δ q pool r p xs)
local notation "B" => (s.desk.s.g.block D)
local notation "Tag" => (remarks l D s.mark q pool (occupied w k q.key))
local notation "K" => (dictionary s w k q pool)
local notation "Shaded" => (Desk.dim (Log.desk (l.openArm h.board k mk δ q pool r p xs)) (dictionary s w k q pool))


variable (top : Topology w) (even : u.m%2=0)
  (routes : Nat→List Nat)
  (canon : q.key=splitKey u w k)
  (c : Census h k q.key pool)


variable (family : Family h k l q pool)

variable (v : (l.openArm h.board k mk δ q pool r p xs).desk.Unsealed sc)
  {y : Nat}

variable (free : Free u s.desk s.mark)
  {line : Nat×Nat}
  (layout : pool=splitPool u w k routes)

local notation "Zed" => (Frontline.mk (Shaded) (Tag) (K))
variable (good : ParentReady h.board k)
  (faces : Faces q h.board.M pool) (wall : Cover h k q.key pool)
  (stock : SleepingStock s w)
  [Std.IsLinearOrder P] [OrderedAdd P]

open Reopen.Gauge (Corresponds PositionFrame Docket)
open Reopen.Gauge.Mixed (Folios)
open Reopen.Gauge.Stack (extend)
set_option maxHeartbeats 2700000
set_option maxRecDepth 7500
set_option linter.unusedSectionVars false
variable [LT P] [Std.LawfulOrderLT P] [DecidableEq P]
  (seq : Along q graph0 pool g e p xs) (rig : Rigid q graph0 h.board)
local notation "Out" => (Log.shade (Z) (K))
open ParityGrowthFork ParityUnits

variable (prior : Folios sc u s w routes) (both : Double s.desk.shelf w)



include h mk pay same u0 lay run c in
theorem splitRest (rest : Rest sc u s w) (inner : Hidden sc u s w) :
    Rest sc u (Zed) (forgetKey w k) := by
  have rv := h.shadedView mk pay same u0 lay run
  have flag := h.flag mk pay
  constructor
  · intro i mi tag z
    cases home : s.mark ((A).g.block i) with
    | some d => exact inner.real i mi d home
    | none =>
      have away : (A).g.block i≠B := by intro eq;rw [eq,flag.1] at home;contradiction
      have old := rv.retained _ (WordSize.realAxis h mi) away
      exact rest.real i mi home (old.1.symm.trans z)
  · intro j mj tag z
    have old : j∈w.cs := List.mem_of_mem_erase mj
    by_cases name : s.mark ((A).g.block (w.stalk j))=some (w.stalk j)
    · have away : (A).g.block (w.stalk j)≠B := by
        intro eq
        rw [eq,flag.1] at name
        have sameLabel := Option.some.inj name
        have present := (h.splitMarks (p:=p) (xs:=xs) mk pay same u0 c tag).1
        change w.stalk j∈(Z).desk.shelf.axes at present
        rw [←sameLabel] at present
        apply ((h.hereAfter mk u0).mp present).2
        unfold RebuildGeometry.slot RebuildMove.bud
        split <;> simp
      have ax : w.stalk j∈s.desk.shelf.axes := by
        unfold Books.stalk
        split <;> first | exact (h.escrow.axes old).1 | exact (h.escrow.axes old).2
      exact rest.face j old name ((rv.retained _ ax away).1.symm.trans z)
    exact inner.face j old name
  intro i d label act
  change (Tag) i=some d at label
  change (Shaded).s.g.role d=.minus at act
  change (Z).desk.s.candidate d=true
  rcases h.readName same label with ⟨_,away,old⟩|⟨j,here,_,root⟩
  · obtain ⟨md,eq,_⟩ := h.escrow.marks _ _ old
    have out : (A).g.block d≠B := fun e=>away (eq.symm.trans e)
    rw [(h.preserved mk same u0 lay run md out).2.2.2.1]
    exact rest.watch i d old ((h.oldRole mk pay same u0 lay run md out).symm.trans act)
  obtain ⟨md,idx,_⟩ := h.splitMarks (xs:=xs) (p:=p) mk pay same u0 c label
  obtain ⟨on,name⟩ := (h.insideIndex mk pay same u0 md).mp (idx.trans here)
  have center : (A).g.block d=B :=
    ((h.tagAll mk pay (h.escrow.loc.scope _ mk _ on)).mp on).1
  rw [h.stemRole mk pay same u0 lay run c label] at act
  by_cases visit : q.key d∈keys q.key xs
  · apply (h.visitedAt mk same u0 lay run center visit).1.mpr
    rw [name]
    exact .inl root.symm
  rw [(h.dormant mk same u0 lay run center visit).1] at act
  contradiction
include h mk pay same u0 lay run even canon family free layout good faces wall stock seq rig prior both
theorem putRest
    (names : Log.mustFold (Z).desk p r=true→l.FreePair t d)
    (keep : Rest sc u s w) (inner : Hidden sc u s w) :
    let v:=Pocket.put (Out) (Tag) (K) (forgetKey w k)
      (l.remaining h.board k mk q xs) xs r p t d routes
    Rest sc u v.result.front v.result.book := by
  have ct : Census h k q.key pool := by
    rw [canon,layout]
    exact h.censusActual (q:=q) (pool:=pool) (p:=p) (xs:=xs) mk pay same u0 stock.cab.top even routes
  have stable := h.splitRest mk pay same u0 lay run ct keep inner
  obtain ⟨app,tree,_,_,_⟩:=h.reheaded mk pay same u0 lay run even routes canon family
    free layout good faces wall stock seq rig prior both
  dsimp only
  unfold Pocket.put Settlement.done
  split
  next hot =>
    have pair:=Thread.free (q:=q) (pool:=pool) (p:=p) (xs:=xs) (t:=t) (d:=d)
      u0.priced (names hot)
    rw [Log.tintOpen (b:=h.board) (m:=mk)] at pair
    have fr : (Zed).desk.shelf.Fresh ((Zed).desk.tag (conduit r xs) t d) :=
      ⟨pair.1,pair.2.1,pair.2.2.1⟩
    have plan:=app.corner.book.plan (b:=app.corner.family) rfl rfl tree (app.corner.free fr)
    have stem : (Zed).desk.s.before (conduit r xs)=some r:=Log.closedStem
    exact stable.latchTurn app fr plan stem
  exact stable


#print axioms putRest
end PortChart.Exit.Station

namespace PortChart.Exit.Station
open WordRelative.Signed
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
  RebuildGeometry RebuildLive RebuildRetire RebuildBorder RebuildGraftDual
  RebuildMachine RebuildBorderShape RebuildRep BoardCalendar ParityBR ParitySenderCuts BoardWalk
open RebuildMove (bud tip)
open ForestLine (Touch)
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {s : Frontline F P} {w : Books P}
  {i j k g r e p t d : Nat} {l : Log F P} {a : Diary} {L : List Nat}
  (h : Station sc u s w) (mk : k∈w.cs) (pay : w.falling s.desk s.mark k = true)
local notation "D" => (bud h.board.w k)
local notation "T" => (tip h.board.w k)
local notation "A" => s.desk.s
local notation "Y" => (s.desk.s.entry D)
local notation "W" => (w.wires s.desk)
variable {key mate : Nat → Nat} {pool : Nat → Roster}
open PortController
variable {δ : Lex P} [Std.IsLinearOrder P] [OrderedAdd P]
  (even : u.m%2=0) (routes : Nat→List Nat)
local notation "Next" => (w.tick s.desk s.mark δ)
local notation "Q" => (bookTiles L T Y key pool mate)
local notation "R" => (father s.desk D)
local notation "Prior" => (l.before (h.shiftBoard δ) δ)
local notation "Key" => (splitKey u w k)
local notation "Pack" => (splitPool u w k routes)
open RebuildGeometry (slot)

open Reopen.Gauge.Mixed (Folios)
variable [DecidableEq P] [LT P] [Std.LawfulOrderLT P]
  (same : l.desk=s.desk) (free : Free u s.desk s.mark)
  (stock : SleepingStock s w)
  (closed : Closed s.desk.s.g s.desk.shelf.M)
  (timed : s.desk.timed (w.cap s.desk s.mark) sc=some δ) (pos : 0<δ)
  {xs : Nat→List Nat} (words : WordReserve u s w xs)
  (prior : Folios sc u s w routes) (both : Double s.desk.shelf w)
local notation "Notes" => (signedNotes s.desk s.mark xs)
local notation "List0" => (Diary.I (Notes) D)
local notation "Read" => (doorRead s.desk.shelf (List0) Y)
local notation "Paid" => (forgetKey (Next) k)
set_option maxHeartbeats 4900000
set_option maxRecDepth 7500
set_option linter.unusedSectionVars false

include h even same free stock closed timed pos prior both words

local notation "V" => (h.withPages l k mk δ (List0) routes (Read) t d)
include mk pay in
theorem withPagesRest
    (price : w.q k+w.q k=δ+δ)
    (names : (V).result.spent=true→l.FreePair t d)
    (keep : Rest sc u s w) (inner : Hidden sc u (s.shift δ) (w.tick s.desk s.mark δ)) : Rest sc u (V).result.front (V).result.book := by
  have font : Typeface u s.desk :=
    ⟨prior.correspon.labels,prior.correspon.sign,prior.correspon.owner⟩
  have assets : Backed sc u s w routes := fun j m _ _ _=>prior.stored j m
  have next := h.advance closed timed pos
  obtain ⟨good,_,clean,cal⟩ :=
    h.paidRefresh same stock.cab stock.vault stock.prior closed timed pos mk pay price
  let address := doorRead s.desk.shelf (List0) Y
  let request := bookTiles (List0) T Y (Key) (Pack) address
  have paid := h.paidStock next stock
  have newPlan : KeyPlan next.refreshed k (Key) (Pack) :=
    next.refreshed.planActual (q:=request) (pool:=(Pack)) (xs:=[]) (p:=0)
      mk pay even routes clean cal paid.cab.top
  have plan := h.originalPlan mk pay next newPlan
  have scope : Carriers h k := by
    intro i mi active ax
    have acts := next.refreshed.carriers (q:=request) (pool:=(Pack)) (xs:=[]) (p:=0)
      mk pay even clean cal paid.cab.top
    rcases acts i mi active ax with flat|⟨j,n⟩
    · exact .inl ⟨flat.small,flat.keys,flat.bare⟩
    exact .inr ⟨j,n.key,n.owned,n.home,n.clear⟩
  have reg := h.registered mk pay even routes assets font free scope
  obtain ⟨v,all⟩ := h.throughSigned mk pay stock.cab words
  have parts := h.structuralParts mk pay v plan all.real all.saved stock.mass
  have faces : Faces request h.board.M (Pack) := by
    apply named (mate:=address) (h.namedByWall mk pay v reg.wall)
    rintro _ ⟨i,mi,off,rfl⟩
    obtain ⟨axis,ai⟩ := v.reach _ mi
    exact (reg.all _ axis ai off).apart
  have lay := plan.group.inside h mk pay next price v parts v.mate
  have rig := (v.clock mk pay next).rigid (key:=(Key)) (pool:=(Pack)) (mate:=address)
  have family := h.postFamily (q:=request) mk pay next reg same price
  have run := cal.priced.thread good lay faces
  change (h.cash l k mk δ (List0) routes (Read) t d).spent=true→l.FreePair t d at names
  rw [h.cashSpent] at names
  have pages := h.clockFolios even routes stock closed timed pos prior
  unfold withPages
  simp only [Log.present (s:=l) (b:=h.shiftBoard δ) (k:=k) (m:=mk) (δ:=δ)]
  have q := keep.shift h δ
  exact next.refreshed.putRest mk pay clean cal lay run even routes rfl family
    free rfl good faces reg.wall paid (lay.sequence faces) rig pages both names ⟨q.real,q.face,q.watch⟩ ⟨inner.real,inner.face⟩



#print axioms withPagesRest
end PortChart.Exit.Station

