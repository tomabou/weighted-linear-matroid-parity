import BoardSolidRow
/-!
Only one table is needed on every old center: its true exposed children,
with their old gauge, and a list containing every old contact. All
partition, singleton and positivity facts are proved, not fields.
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
variable {δ : Lex P} 
  (even : u.m%2=0) (routes : Nat→List Nat)
local notation "Next" => (w.tick s.desk s.mark δ)
local notation "Q" => (bookTiles L T Y key pool mate)
local notation "R" => (father s.desk D)
local notation "Prior" => (l.before (h.shiftBoard δ) δ)
local notation "Key" => (splitKey u w k)
local notation "Pack" => (splitPool u w k routes)
open RebuildGeometry (slot)

structure Registered (h : Station sc u s w) (k : Nat)
    (key : Nat→Nat) (pool : Nat→Roster) : Prop where
  wall : Cover h k key pool
  all : ∀ i∈h.board.w.panel, w.sets k i=true → i≠tip h.board.w k →
    InChild h.refreshed k key (pool (key i)) (key i)

include h
variable (next : Station sc u (s.shift δ) (w.tick s.desk s.mark δ))
include next
include mk pay in
theorem originalPlan (plan : KeyPlan next.refreshed k key pool) :
    KeyPlan h k key pool := by
  refine ⟨⟨plan.census.line,plan.census.pair,plan.census.head⟩,?_,plan.pair⟩
  intro j mj ne pos i mi y my ai ay bi by0
  have old := (h.escrow.atKey mj bi).trans
    (((h.tagAll mk pay (h.rowOrder.mem_iff.mpr mi)).mp ai).1)
  have shifted : 0<(Next).q j := by
    rw [h.buried mk pay mj ne old]
    exact pos
  exact plan.group _ mj ne shifted _ mi _ my ai ay bi by0

theorem paidStock [Std.IsLinearOrder P] (stock : SleepingStock s w) :
    SleepingStock next.freshen (Next) := by
  have after := stock.cab.shift δ
  exact ⟨⟨after.top,after.kept⟩,stock.vault,fun _ _=>Std.le_refl _,stock.mass.ticked h.escrow.toNetwork δ⟩

include mk pay
omit next in
theorem oldFacts (cards : Cards u s w a) (exit : a.J D=[D])
    (plan : KeyPlan h k key pool) (mass : Substantial s.desk s.mark w)
    (reg : Registered h k key pool) (v : Door h k (a.I D)) :
    Parts (a.I D) T key pool (W) ∧
      Faces (bookTiles (a.I D) T Y key pool mate) h.board.M pool := by
  have on := (h.flag mk pay).2
  have pa := (h.returning mk pay).1
  have closed := cards.traces.full _ _ on pa
  have visit := cards.saved.fork _ _ on pa
  rw [exit] at closed visit
  refine ⟨h.structuralParts mk pay v plan closed visit mass,?_⟩
  apply named (h.namedByWall mk pay v reg.wall)
  rintro _ ⟨i,mi,off,rfl⟩
  obtain ⟨axis,ai⟩ := v.reach _ mi
  exact (reg.all i axis ai off).apart

variable [Std.IsLinearOrder P] [OrderedAdd P]
theorem postFamily {q : Tiles} (reg : Registered h k q.key pool)
    (same : l.desk=s.desk) (price : w.q k+w.q k=δ+δ) :
    Family next.refreshed k (Prior) q pool := by
  intro i mi ai ni
  exact h.ledgerChild mk pay next same price (reg.all _ mi ai ni) rfl

#print axioms originalPlan
#print axioms paidStock
#print axioms oldFacts
#print axioms postFamily
end PortChart.Exit.Station
