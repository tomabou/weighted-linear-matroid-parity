import WordGaugeEntryRun
import PortChartRoundEvent
namespace PortChart.Exit.Station
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
  RebuildGeometry RebuildLive RebuildRetire RebuildBorder RebuildGraftDual
  RebuildMachine RebuildBorderShape RebuildRep BoardCalendar ParityBR ParitySenderCuts BoardWalk
open RebuildMove (bud tip)
open ForestLine (Touch)
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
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
variable {δ : ParityPrice.Lex P} [Std.IsLinearOrder P] [OrderedAdd P]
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




structure Cascade (s:Log F P) (B:RebuildLive.State F (ParityPrice.Lex P)) (k g r:Nat) (mk:k∈B.w.keys)
    (sc:Scalars P) (δ:ParityPrice.Lex P) (q:Tiles) (pool:Nat→Roster) (e p:Nat) (xs:Legs)
    (cells:Nat→Roster) (G:ParityBR.Graph Nat) (t d:Nat) (out:Book P):Prop where
  thread:Thread s B k g r mk sc δ q pool e p xs
  paid:Break s B k r g mk sc δ
  layout:Inside q G B k g
  seq:Along q G pool g e p xs
  post:let z:=(s.openArm B k mk δ q pool r p xs).shade cells
       out = if Log.mustFold z.desk p r then (z.fold (conduit r xs) t d).desk.s else z.desk.s

def descent (h:Station sc u s w) (l:Log F P) (k:Nat) (mk:k∈w.cs)
    (δ:ParityPrice.Lex P) (routes:Nat→List Nat) (storage:Nat→Nat→List Nat) (t d:Nat)
    (out:Book P) :=
  let B:=h.shiftBoard δ
  let q:=Chronicle.tileRequest u s w routes storage k
  let pool:=splitPool u w k routes
  let r:=father s.desk (bud h.board.w k)
  let g:=s.desk.s.entry (bud h.board.w k)
  let v:=orient B k r g (q.mate q.t) mk
  Cascade (l.before B δ) B k g r mk sc δ q pool v.1 v.2
    (itinerary q B k g r mk) (dictionary s w k q pool) ((w.tick s.desk s.mark δ).wires (s.desk.bump δ)) t d out

theorem settled {z:Log F P} {marks:Nat→Option Nat} {pool:Nat→Roster}
    {w:Books P} {kids:List Nat} {xs:Legs} {routes:Nat→List Nat}:
    (Pocket.put z marks pool w kids xs r p t d routes).result.front.desk.s=
      if Log.mustFold z.desk p r then (z.fold (conduit r xs) t d).desk.s else z.desk.s:=by
  unfold Pocket.put Settlement.done
  split <;> rfl

include h even same free stock closed timed pos prior lib
local notation "V" => (h.withPages l k mk δ (List0) routes (Read) t d)
include mk pay in
theorem releaseCascade (price : w.q k+w.q k=δ+δ):
    h.descent l k mk δ routes storage t d (V).result.front.desk.s := by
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

  have run := cal.priced.thread good lay faces
  refine ⟨run,cal.priced,lay,lay.sequence faces,?_⟩
  unfold withPages
  simp only [Log.present (s:=l) (b:=h.shiftBoard δ) (k:=k) (m:=mk) (δ:=δ)]
  exact settled

#print axioms releaseCascade
end PortChart.Exit.Station
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w : Books P}
  {xs routes : Nat→List Nat} {h : Harvest F P} {i j : Nat} {storage : Nat→Nat→List Nat}
variable {z : Frontline F P} {b : Books P} {k t d : Nat} {δ : ParityPrice.Lex P}
open ParityGuard (Closed)
open ParityGuard ParityBud ParitySenderTrack BoardCalendar
open Station (forgetKey)
variable {l : Log F P} {q : Pocket F P} {r : Nat} {c : Cutout}

variable {a : RoundState sc u s w routes storage}

theorem RoundState.Release.releasedCascade
    (old:RoundState.Release a l δ t d k q)
    (event:RoundState.Trigger a δ) (same:l.desk=s.desk):
    a.mounted.st.descent l k old.mature.1 δ routes storage t d q.result.front.desk.s:=by
  have st:=a.mounted.st
  have take:=old.cash
  simp only [Station.pull,old.selected,dite_eq_left old.mature.1,Option.some.injEq] at take
  have hand:=st.releaseCascade (t:=t) (d:=d) old.mature.1 old.mature.2.1 a.even routes same a.mounted.free
    a.mounted.stock event.closed event.timed event.pos a.folios a.prior old.mature.2.2
  rw [take] at hand
  exact hand

#print axioms RoundState.Release.releasedCascade
end PortChart.Exit
