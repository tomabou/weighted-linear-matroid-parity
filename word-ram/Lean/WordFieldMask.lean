import WordFieldRelease
import WordFieldOne
/-! Preserve the precomputable support through the original release,
including the same clock winner, order, child evidence and optional
post-latch. Support is just the old live roster minus both selected
endpoints, known before any field updates. -/
namespace WordField
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Sweeper
open WordOrbit.Address
open FiveStore (Op Store eval dense width)
open FiveStoreBudget (tick tick_spec adds forced run)
open PortOwnership (Owned Lift)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s z y : Frontline F P} {w : Books P}
  {name : Nat→Nat} {S T U : Store F} {i j r d top b n m c k : Nat}
  {es fs : List (Op F)}

def MaskOpening (s z : Frontline F P) (row col bud cap : Nat) :=
  ∃ (y : Frontline F P) (p : Plan) (lost : List Nat),
    y.desk.shelf.Sparse ∧ (∀i,live y i↔live s i ∧ ¬(i=row ∨ i=col)) ∧
    (∀i,live z i→live s i→live y i) ∧
    Change s y (.openAt row col) [bud] ∧ Change y z p lost ∧ Gate.Can y z p ∧ (∀l∈lost,live y l) ∧ lost.length≤cap

end WordField
namespace PortChart.Exit.Station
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

open PortController (grand)
local notation "Rest" => (forgetKey w k)
variable {storage : Nat→Nat→List Nat}


include h mk pay same u0 lay run

variable (prior : Folios sc u s w routes) (both : Double s.desk.shelf w)
include even canon family free layout good faces wall stock seq rig prior both

theorem maskedOpen
    (names : Log.mustFold (Z).desk p r=true→l.FreePair t d) :
    let v:=Pocket.put (Out) (Tag) (K) (forgetKey w k)
      (l.remaining h.board k mk q xs) xs r p t d routes
    WordField.MaskOpening s v.result.front (w.link k).1 (w.link k).2 D q.units.length := by
  obtain ⟨app,tree,_,_,_⟩:=h.reheaded mk pay same u0 lay run even routes canon family
    free layout good faces wall stock seq rig prior both
  have use (hot:Log.mustFold (Z).desk p r=true) :
      (Zed).desk.shelf.Fresh ((Zed).desk.tag (conduit r xs) t d) := by
    have pair:=Thread.free (q:=q) (pool:=pool) (p:=p) (xs:=xs) (t:=t) (d:=d)
      u0.priced (names hot)
    rw [Log.tintOpen (b:=h.board) (m:=mk)] at pair
    exact ⟨pair.1,pair.2.1,pair.2.2.1⟩
  have small : ∀i,WordField.live (Zed) i↔WordField.live s i ∧ ¬(i=(w.link k).1 ∨ i=(w.link k).2) :=
    fun _=>h.hereAfter (q:=q) (pool:=pool) (xs:=xs) (p:=p) mk u0
  have changed:=h.opensAt mk pay same u0 lay run
  have sparse := app.corner.sparse
  unfold Pocket.put Settlement.done
  dsimp only
  split
  next hot =>
    have fr:=use hot
    have plan:=app.corner.book.plan (b:=app.corner.family) rfl rfl tree (app.corner.free fr)
    refine ⟨(Zed),_,_,sparse,small,?_,changed,WordField.latchStep sparse fr plan,
      WordField.Gate.attachment app.corner tree fr plan,
      WordField.Gate.liveDonors (s:=(Zed)) _ app.escrow _,?_⟩
    · intro i m old
      have z : i∈((Zed).desk.shelf.applyClip ((Zed).desk.tag (conduit r xs) t d)).axes := m
      rcases Shelf.axisRead.mp z with present|⟨_,pair⟩
      · exact present
      change i∈s.desk.shelf.axes at old
      rw [←same] at old
      change i=t ∨ i=d at pair
      exact False.elim (pair.elim (fun eq=>(names hot).1 (eq ▸ old))
        (fun eq=>(names hot).2.1 (eq ▸ old)))
    · apply Nat.le_trans (Sweeper.Evict.bound _ _ _)
      simpa only [conduit,Cutout.keys,ite_true,List.nil_append,List.length_map,List.length_reverse]
        using run.bound
  refine ⟨(Zed),.idle,[],sparse,small,fun _ m _=>m,changed,?_,.inl rfl,by simp,Nat.zero_le _⟩
  exact ⟨fun _ _ m n req _=>⟨m,n,req⟩,
    fun i _ j _=>congrFun (congrFun (WordField.idle (Zed).desk.shelf.M) i) j⟩

#print axioms maskedOpen
end PortChart.Exit.Station
namespace PortChart.Exit.Station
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
variable {storage : Nat→Nat→List Nat} (lib : PortChart.Exit.Archive u s w routes storage)
local notation "Notes" => (signedNotes s.desk s.mark (indexWords s w storage))
local notation "List0" => (Diary.I (Notes) D)
local notation "Read" => (doorRead s.desk.shelf (List0) Y)
local notation "Paid" => (forgetKey (Next) k)
set_option maxHeartbeats 4900000
set_option maxRecDepth 7500
set_option linter.unusedSectionVars false



include h even same free stock closed timed pos prior both lib

local notation "V" => (h.withPages l k mk δ (List0) routes (Read) t d)
include mk pay in
theorem releaseMask
    (price : w.q k+w.q k=δ+δ)
    (names : (V).result.spent=true→l.FreePair t d) :
    WordField.MaskOpening s (V).result.front (w.link k).1 (w.link k).2 D
      (Chronicle.tileRequest u s w routes storage k).units.length := by
  have font : Typeface u s.desk :=
    ⟨prior.correspon.labels,prior.correspon.sign,prior.correspon.owner⟩
  have assets : Backed sc u s w routes := fun j m _ _ _=>prior.stored j m
  have words := (lib.main.read h.escrow.toNetwork h.ports).words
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
  have pages:=h.clockFolios even routes stock closed timed pos prior

  unfold withPages
  simp only [Log.present (s:=l) (b:=h.shiftBoard δ) (k:=k) (m:=mk) (δ:=δ)]
  have r0:=next.refreshed.maskedOpen mk pay clean cal lay run even routes rfl family
    free rfl good faces reg.wall paid (lay.sequence faces) rig pages both names
  obtain ⟨y,p,lost,v',small,remain,c,c',able,donors,n⟩:=r0
  exact ⟨y,p,lost,v',small,remain,⟨c.keeps,c.eq⟩,c',able,donors,n⟩

#print axioms releaseMask
end PortChart.Exit.Station
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w : Books P}
  {xs routes : Nat→List Nat} {h : Harvest F P} {i j : Nat} {storage : Nat→Nat→List Nat}
variable {z : Frontline F P} {b : Books P} {k t d : Nat} {δ : Lex P}
open ParityGuard (Closed)
open ParityGuard ParityBud ParitySenderTrack BoardCalendar
open Station (forgetKey)
variable {l : Log F P} {q : Pocket F P} {r : Nat} {c : Cutout}

variable {a : RoundState sc u s w routes storage}
theorem RoundState.Release.fieldMask 
    (old:RoundState.Release a l δ t d k q)
    (event:RoundState.Trigger a δ) (same:l.desk=s.desk)
    (names:q.result.spent=true→l.FreePair t d) :
    s.desk.shelf.M (w.link k).1 (w.link k).2≠0 ∧
    WordField.MaskOpening s q.result.front (w.link k).1 (w.link k).2 (w.stalk k)
      (Chronicle.tileRequest u s w routes storage k).units.length := by
  have st:=a.mounted.st
  refine ⟨(st.sealed a.mounted.stock.cab old.mature.1).1,?_⟩
  have take:=old.cash
  simp only [Station.pull,old.selected,dite_eq_left old.mature.1,Option.some.injEq] at take
  have hand:=st.releaseMask old.mature.1 old.mature.2.1 a.even routes same a.mounted.free a.mounted.stock
    event.closed event.timed event.pos a.folios a.both a.prior old.mature.2.2 (by rw [take];exact names)
  rw [take] at hand
  obtain ⟨y,p,lost,v,small,remain,c,c',able,donors,n⟩:=hand
  exact ⟨y,p,lost,v,small,remain,⟨c.keeps,c.eq⟩,c',able,donors,n⟩
#print axioms RoundState.Release.fieldMask
end PortChart.Exit

