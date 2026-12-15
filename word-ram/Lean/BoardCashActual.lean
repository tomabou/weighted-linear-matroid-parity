import BoardCash
/-!
Return to an actual Station, including the mark directory, sleeping
ports, ledger and fresh-name accounting, after a selected falling cap.
One old BR4 rectangle matching is used; no matching or entry is required
on the released chart.
-/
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

variable [DecidableEq P] [LT P] [Std.LawfulOrderLT P]
  (same : l.desk=s.desk) (free : Free u s.desk s.mark)
  (stock : SleepingStock s w)
  (closed : Closed s.desk.s.g s.desk.shelf.M)
  (timed : s.desk.timed (w.cap s.desk s.mark) sc=some δ) (pos : 0<δ)
  (cards : Cards u s w a)
include h even same free stock closed timed pos cards

include mk pay
set_option maxHeartbeats 1800000 in
theorem cashActual
    (price : w.q k+w.q k=δ+δ) (exit : a.J D=[D])
    (reg : Registered h k (Key) (Pack))
    (cache : Match (W) (stays (a.I D) (· = Y)) mate)
    (names : (h.cash l k mk δ (a.I D) routes mate t d).spent=true→l.FreePair t d) :
    (h.cash l k mk δ (a.I D) routes mate t d).Sound sc u l δ := by
  have next := h.advance closed timed pos
  obtain ⟨good,adjust,clean,cal⟩ :=
    h.paidRefresh same stock.cab stock.vault stock.prior closed timed pos mk pay price
  let request := bookTiles (a.I D) T Y (Key) (Pack) mate
  have paid := h.paidStock next stock
  have newPlan : KeyPlan next.refreshed k (Key) (Pack) :=
    next.refreshed.planActual (q:=request) (pool:=(Pack)) (xs:=[]) (p:=0)
      mk pay even routes clean cal paid.cab.top
  have plan := h.originalPlan mk pay next newPlan
  have v := h.door mk pay cards exit
  obtain ⟨parts,faces⟩ := h.oldFacts (mate:=mate) mk pay cards exit plan stock.mass reg v
  have lay := plan.group.inside h mk pay next price v parts cache
  have rig := (v.clock mk pay next).rigid (key:=(Key)) (pool:=(Pack)) (mate:=mate)
  have family := h.postFamily (q:=request) mk pay next reg same price
  have run := cal.priced.thread good lay faces
  rw [h.cashSpent] at names
  refine h.payable adjust ?_
  unfold cash
  simp only [Log.present (s:=l) (b:=h.shiftBoard δ) (k:=k) (m:=mk) (δ:=δ)]
  exact next.refreshed.stationComplete mk pay clean cal lay run even routes rfl family
    free rfl good faces reg.wall paid (lay.sequence faces) rig names

#print axioms cashActual
end PortChart.Exit.Station
