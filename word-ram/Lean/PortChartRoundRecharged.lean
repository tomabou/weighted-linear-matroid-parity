import BoardChronicleStatic
import PortChartRoundLatch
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
local notation "Notes" => (signedNotes s.desk s.mark xs)
local notation "List0" => (Diary.I (Notes) D)
local notation "Read" => (doorRead s.desk.shelf (List0) Y)
local notation "Paid" => (forgetKey (Next) k)
set_option maxHeartbeats 4900000
set_option maxRecDepth 7500
set_option linter.unusedSectionVars false

variable {f : FiveRoundsLedger.Family} {label : Nat→Nat}
include h even same free stock closed timed pos prior both words

local notation "V" => (h.withPages l k mk δ (List0) routes (Read) t d)
include mk pay in
theorem withPagesLatch
    (price : w.q k+w.q k=δ+δ)
    (names : (V).result.spent=true→l.FreePair t d)
    (place : Chronicle.Placement u w f label) (forest : PortLedger.Forest (grand u) f)
    (spent : (V).result.spent=true) : BareLatch sc u (V).result (Paid) t d := by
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
  have updated : Chronicle.Placement u (Next) f label :=
    place.rebind (Chronicle.fixed (v:=(Next)) rfl (fun _ _=>rfl))
  unfold withPages at spent ⊢
  simp only [Log.present (s:=l) (b:=h.shiftBoard δ) (k:=k) (m:=mk) (δ:=δ)] at spent ⊢
  exact next.refreshed.putLatch mk pay clean cal lay run even routes rfl family
    free rfl good faces reg.wall paid (lay.sequence faces) rig pages both names updated forest spent


#print axioms withPagesLatch
end PortChart.Exit.Station

namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable
open ParityDefect (defect)
open ParityBridge (Basis)
open PortPivot (normalized)
open Reopen Reopen.Gauge Reopen.Gauge.Heritage Reopen.Gauge.Mixed
open PortController (span)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
set_option maxRecDepth 7000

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
theorem RoundState.Release.bareLatch {f : FiveRoundsLedger.Family} {label : Nat→Nat} (old:RoundState.Release a l δ t d k q)
    (event:RoundState.Trigger a δ) (same:l.desk=s.desk) 
    (names:q.result.spent=true→l.FreePair t d)
    (place : Chronicle.Placement u w f label)
    (forest : PortLedger.Forest (PortController.grand u) f)
    (spent : q.result.spent=true) :
    Station.BareLatch sc u q.result (forgetKey (w.tick s.desk s.mark δ) k) t d := by
  have st:=a.mounted.st
  have take:=old.cash
  simp only [Station.pull,old.selected,dite_eq_left old.mature.1,Option.some.injEq] at take
  rw [←take] at names spent ⊢
  exact st.withPagesLatch old.mature.1 old.mature.2.1 a.even routes same a.mounted.free a.mounted.stock
    event.closed event.timed event.pos (a.prior.main.read st.escrow.toNetwork st.ports).words a.folios a.both old.mature.2.2 names place forest spent
#print axioms RoundState.Release.bareLatch
end PortChart.Exit
