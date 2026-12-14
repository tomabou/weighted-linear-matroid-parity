import PortOwnerGate
import BoardChronicleHandoff
import BoardChronicleTiles
import BoardChroniclePalette
set_option linter.deprecated false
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
set_option maxHeartbeats 5500000
set_option maxRecDepth 7500
set_option linter.unusedSectionVars false
variable [LT P] [Std.LawfulOrderLT P] [DecidableEq P]
  (seq : Along q graph0 pool g e p xs) (rig : Rigid q graph0 h.board)
local notation "Out" => (Log.shade (Z) (K))
open ParityGrowthFork ParityUnits

open PortController (grand)
local notation "Rest" => (forgetKey w k)
variable {storage : Nat→Nat→List Nat}


open ParityCode (Ctrl)
open PortChart (Runs)
open TensorBlocks (Table)
open PortOwnerView (Paired AwakeView)
open PortOwnerView.Arm (restore rate Arrival Parcel Stated)
open PortEpoch.Physical.Schur (retireRoster)
open PortBill (physical)
open PortGauge.Trim.Yard (vault)
variable {τ:Table} {ρ:Nat} {fuel:List Nat} {rr:PortRoster.Roster} {st:FiveStore.Store F}
    {x:Ctrl F P} {f past:Nat→Nat} {raw:Desk F P} {marks:Nat→Option Nat}
local notation "Start" => (vault u.n ρ+8*(PortBill.physical u.n*PortBill.physical u.n))
local notation "Drop" => (retireRoster rr (Prod.fst (Books.link w k)) (Prod.snd (Books.link w k)))
def Painted (τ:Table) (ρ:Nat) (fuel:List Nat) (rr:PortRoster.Roster) (st:FiveStore.Store F)
    (x y:Ctrl F P) (f past:Nat→Nat) (bill:List Nat) (sc:Scalars P) (u:Input F P) (s:Frontline F P) (w:Books P) (k:Nat)
    (short:RebuildLive.State F (Lex P)) (t d:Nat) (routes:Nat→List Nat) (h0:Pocket F P) :=
  ∃ (z:Log F P) (mark:Nat→Option Nat) (pool:Nat→Roster) (xs:Legs) (r p:Nat),
    let pre := Frontline.mk z.desk mark pool
    h0=Pocket.put z mark pool (forgetKey w k) h0.result.kids xs r p t d routes ∧
    ∃app:Turnstile sc u pre (forgetKey w k),
    Fork app.corner.family r p (conduit r xs) ∧
    ParityGuard.Outside pre.desk.s.g r p ∧
    pre.desk.shelf.B=s.desk.shelf.B ∧ pre.desk.shelf.N=s.desk.shelf.N ∧
    pre.desk.shelf.D=RebuildRep.D short.w ∧ pre.desk.shelf.E=RebuildRep.E short.w ∧
    pre.desk.shelf.M=short.M ∧ pre.desk.shelf.K=s.desk.shelf.K ∧
    (∀i j,PortChart.Exit.owns s.desk s.mark i j→j≠w.stalk k→PortChart.Exit.owns pre.desk pre.mark i j) ∧
    (h0.result.spent=true→pre.desk.shelf.Fresh (pre.desk.tag (conduit r xs) t d)) ∧
    PortChart.Exit.Mirror pre (forgetKey w k) routes ∧
    (∃saved,PortChart.Exit.Library u pre (forgetKey w k) routes saved) ∧
    ∃z₀ S γ d₁ ds₁,Arrival τ u ρ S r γ p k xs fuel rr st x z₀ y w f past routes pre.desk d₁ pre.mark ds₁ bill


variable (prior : Folios sc u s w routes) (both : Double s.desk.shelf w)
include h mk pay same u0 lay run even canon family free layout good faces wall stock seq rig prior both

theorem deliverPainted
    (mirror : PortChart.Exit.Mirror s w routes) (lib : PortChart.Exit.Library u s w routes storage)
    (names : Log.mustFold (Z).desk p r=true→l.FreePair t d)
    (e₀ : AwakeView s.desk raw s.mark marks) (pairs : Paired w)
    (data : Parcel τ u ρ k x w raw marks routes f past fuel)
    (live : PortClip.Live τ u st x) (en : PortRoster.Encoded τ u (Drop) x)
    (roster : PortRoster.Shows (PortBill.physical u.n) rr false s.desk.shelf.rows s.desk.shelf.cols)
    (data₀ : Stated x (Start) r g q.t (q.mate q.t) q.run)
    (act : x.index 36≠0 ↔ Touch (retired h.board k mk).M r g)
    (last : p=(orient h.board k r g (q.mate q.t) mk).2)
    (way : xs=itinerary q h.board k g r mk) :
    let v:=Pocket.put (Out) (Tag) (K) (forgetKey w k)
      (l.remaining h.board k mk q xs) xs r p t d routes
    ∃y bill,Runs sc u (restore τ) x y (rate u.n (List.length bill)) ∧
      Painted τ ρ fuel (Drop) st x y f past bill sc u s w k (retired h.board k mk) t d routes v:=by
  obtain ⟨app,tree,external,_,_⟩:=h.reheaded mk pay same u0 lay run even routes canon family
    free layout good faces wall stock seq rig prior both
  have use (hot:Log.mustFold (Z).desk p r=true) :
      (Zed).desk.shelf.Fresh ((Zed).desk.tag (conduit r xs) t d) := by
    have pair:=Thread.free (q:=q) (pool:=pool) (p:=p) (xs:=xs) (t:=t) (d:=d)
      u0.priced (names hot)
    rw [Log.tintOpen (b:=h.board) (m:=mk)] at pair
    exact ⟨pair.1,pair.2.1,pair.2.2.1⟩
  dsimp only
  have tab: (Zed).desk.shelf =
        ForestLine.Executable.Shelf.mk s.desk.shelf.B s.desk.shelf.N
          (RebuildRep.D (retired h.board k mk).w) (RebuildRep.E (retired h.board k mk).w)
          (retired h.board k mk).M s.desk.shelf.K:=by
      change (Z).desk.shelf=_
      rw [(Thread.table (s:=l) (b:=h.board) (k:=k) (m:=mk) (xs:=xs) (q:=q)
        (δ:=δ) (p:=p) (r:=r) (pool:=pool)).1]
      rw [←same];rfl
  have tabB:=congrArg ForestLine.Executable.Shelf.B tab
  have tabN:=congrArg ForestLine.Executable.Shelf.N tab
  have tabD:=congrArg ForestLine.Executable.Shelf.D tab
  have tabE:=congrArg ForestLine.Executable.Shelf.E tab
  have tabM:=congrArg ForestLine.Executable.Shelf.M tab
  have tabK:=congrArg ForestLine.Executable.Shelf.K tab
  have sides:=PortEpoch.Physical.Schur.retiredShows («Y»:=(Zed)) (δ:=δ)
    h mk roster tabB tabN tabD tabE
  have hist : Backed sc u s w routes:=fun j m _ _ _=>prior.stored j m
  obtain ⟨z₀,y,S,d₁,ds₁,bill,step,finished⟩:=
    PortOwnerView.Arm.arrive h mk pay same u0 lay run canon layout e₀ app stock.cab.top
      pairs hist data live en sides data₀ act last way
  refine ⟨y,bill,step,(Out),(Tag),(K),xs,r,p,?_,app,tree,external,tabB,
      tabN,tabD,tabE,tabM,
      tabK,h.holdsOwners mk pay same u0 lay run,?_,
      h.mirrorAfter mk pay same u0 lay run stock.cab.top even routes canon layout app mirror,
      ⟨storage,h.libraryAfter mk pay same u0 lay run stock.cab.top even routes canon layout app stock.cab both lib⟩,
      z₀,S,_,d₁,ds₁,finished⟩
  · unfold Pocket.put
    rw [Settlement.kidsDone]
  change (Settlement.done (Out) (Tag) (K) (forgetKey w k)
      (l.remaining h.board k mk q xs) xs r p t d).spent=true→_
  rw [Settlement.spentDone]
  exact use

#print axioms deliverPainted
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




open ParityCode (Ctrl)
open PortChart (Runs)
open TensorBlocks (Table)
open PortOwnerView (Paired AwakeView)
open PortOwnerView.Arm (restore rate Arrival Parcel Stated)
open PortEpoch.Physical.Schur (retireRoster)
open PortBill (physical)
open PortGauge.Trim.Yard (vault)
variable {τ:Table} {ρ:Nat} {fuel:List Nat} {rr:PortRoster.Roster} {st:FiveStore.Store F}
    {x:Ctrl F P} {f past:Nat→Nat} {raw:Desk F P} {marks:Nat→Option Nat}
local notation "Start" => (vault u.n ρ+8*(PortBill.physical u.n*PortBill.physical u.n))
local notation "Drop" => (retireRoster rr (Prod.fst (Books.link w k)) (Prod.snd (Books.link w k)))

local notation "Request" => (PortChart.Exit.Chronicle.tileRequest u s w routes storage k)


include h even same free stock closed timed pos prior both lib

local notation "V" => (h.withPages l k mk δ (List0) routes (Read) t d)
include mk pay in
theorem readyPainted
    (mirror : PortChart.Exit.Mirror s w routes)
    (price : w.q k+w.q k=δ+δ)
    (names : (V).result.spent=true→l.FreePair t d)
    (e₀ : AwakeView (h.advance closed timed pos).freshen.desk raw s.mark marks) (pairs : Paired w)
    (data : Parcel τ u ρ k x (Next) raw marks routes f past fuel)
    (live : PortClip.Live τ u st x) (en : PortRoster.Encoded τ u (Drop) x)
    (roster : PortRoster.Shows (PortBill.physical u.n) rr false s.desk.shelf.rows s.desk.shelf.cols)
    (data₀ : Stated x (Start) R Y (Request).t ((Request).mate (Request).t) (Request).run)
    (act : x.index 36≠0 ↔ Touch (retired (h.shiftBoard δ) k mk).M R Y) :
    ∃y bill,Runs sc u (restore τ) x y (rate u.n (List.length bill)) ∧
      Painted τ ρ fuel (Drop) st x y f past bill sc u s (Next) k (retired (h.shiftBoard δ) k mk)
        t d routes (V) := by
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
  have filed := h.clockLibrary routes closed timed pos lib.main
  have shown : PortChart.Exit.Mirror next.freshen (Next) routes := mirror

  unfold withPages
  simp only [Log.present (s:=l) (b:=h.shiftBoard δ) (k:=k) (m:=mk) (δ:=δ)]
  exact next.refreshed.deliverPainted mk pay clean cal lay run even routes rfl family
    free rfl good faces reg.wall paid (lay.sequence faces) rig pages both shown filed names
    e₀ pairs data live en roster data₀ act rfl rfl

#print axioms readyPainted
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

open ParityCode (Ctrl)
open PortChart (Runs)
open TensorBlocks (Table)
open PortOwnerView (Paired AwakeView)
open PortOwnerView.Arm (restore rate Arrival Parcel Stated)
open PortEpoch.Physical.Schur (retireRoster)
open PortBill (physical)
open PortGauge.Trim.Yard (vault)
variable {τ:Table} {ρ:Nat} {fuel:List Nat} {rr:PortRoster.Roster} {st:FiveStore.Store F}
    {x:Ctrl F P} {f past:Nat→Nat} {raw:Desk F P} {marks:Nat→Option Nat}
local notation "Start" => (vault u.n ρ+8*(PortBill.physical u.n*PortBill.physical u.n))
local notation "Drop" => (retireRoster rr (Prod.fst (Books.link w k)) (Prod.snd (Books.link w k)))

open PortEpoch.Physical.Schur (parent gate)
open RebuildRetire (retired)
open ForestLine (Touch)
local notation "Work" => (Chronicle.tileRequest u s w routes storage k)
local notation "Father" => (parent s w k)
local notation "Gate" => (gate s w k)
local notation "After" => (w.tick s.desk s.mark δ)
set_option maxHeartbeats 6000000
set_option maxRecDepth 7500
set_option linter.unusedSectionVars false

theorem RoundState.Release.paintedRun
    (old:RoundState.Release a l δ t d k q)
    (event:RoundState.Trigger a δ) (same:l.desk=s.desk)
    (mirror : PortChart.Exit.Mirror s w routes)
    (names:q.result.spent=true→l.FreePair t d)
    (e₀ : AwakeView ((a.mounted.st.advance event.closed event.timed event.pos).freshen.desk) raw s.mark marks)
    (pairs : Paired w) (data : Parcel τ u ρ k x (After) raw marks routes f past fuel)
    (live : PortClip.Live τ u st x) (en : PortRoster.Encoded τ u (Drop) x)
    (roster : PortRoster.Shows (PortBill.physical u.n) rr false s.desk.shelf.rows s.desk.shelf.cols)
    (data₀ : Stated x (Start) (Father) (Gate) (Work).t ((Work).mate (Work).t) (Work).run)
    (act : x.index 36≠0 ↔ Touch (retired (a.mounted.st.shiftBoard δ) k old.mature.1).M (Father) (Gate)) :
    ∃y bill,Runs sc u (restore τ) x y (rate u.n (List.length bill)) ∧
      Station.Painted τ ρ fuel (Drop) st x y f past bill sc u s (After) k
        (retired (a.mounted.st.shiftBoard δ) k old.mature.1) t d routes q := by
  have stat:=a.mounted.st
  have take:=old.cash
  simp only [Station.pull,old.selected,dif_pos old.mature.1,Option.some.injEq] at take
  have hand:=stat.readyPainted old.mature.1 old.mature.2.1 a.even routes same a.mounted.free a.mounted.stock
    event.closed event.timed event.pos a.folios a.both a.prior mirror old.mature.2.2 (by rw [take];exact names)
    e₀ pairs data live en roster data₀ act
  rw [take] at hand
  exact hand
#print axioms RoundState.Release.paintedRun
end PortChart.Exit

