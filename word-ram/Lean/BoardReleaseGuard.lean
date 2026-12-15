import BoardDropFrozen
/-! A paid split never creates a reserve guard obligation from an
old forward unit. New child marks can be arbitrary for this lemma. -/
namespace PortChart.Exit.Station
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
  RebuildGeometry RebuildLive RebuildRetire RebuildBorder RebuildGraftDual
  RebuildMachine RebuildBorderShape RebuildChildren BoardCalendar ParityBR ParitySenderCuts BoardWalk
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
variable {δ : Lex P} {x y : Nat} 
include h

omit h in
def forgetKey (w : Books P) (k : Nat) : Books P := {w with cs:=w.cs.erase k}

structure SplitView (h : Station sc u s w) (k : Nat) (mk : k∈w.cs)
    (a : Desk F P) (name : Nat→Option Nat) : Prop where
  matrix : a.shelf.M = (retired h.board k mk).M
  retained : ∀ i∈s.desk.shelf.axes, s.desk.s.g.block i ≠ s.desk.s.g.block (bud h.board.w k) →
    a.s.g.role i=s.desk.s.g.role i ∧ name (a.s.g.block i)=s.mark (s.desk.s.g.block i)

include mk pay
variable {desk : Desk F P} {name : Nat→Option Nat}

theorem reserveAfter (cab : Cabinet s w) (vault : Reserve s.desk s.mark w)
    (q : SplitView h k mk desk name) : Reserve desk name (forgetKey w k) := by
  have good := h.locked mk pay cab vault
  intro j mj y label active i inside edge
  have old : j∈w.cs := List.mem_of_mem_erase mj
  have has : ∃ x, s.mark ((A).g.block (w.link j).1)=some x ∧ (A).g.role x≠.minus := by
    by_cases live : (A).g.block (w.link j).1=(A).g.block D
    · have right := h.flag mk pay
      rw [live];exact ⟨D,right.1,by rw [right.2];decide⟩
    change name (desk.s.g.block (w.link j).1)=some y at label
    rw [(q.retained _ (h.escrow.axes old).1 live).2] at label
    obtain ⟨axis,eq,_⟩ := h.escrow.marks _ _ label
    have away : (A).g.block y≠(A).g.block D := fun e=>live (eq.symm.trans e)
    exact ⟨y,label,fun minus=>active ((q.retained _ axis away).1.trans minus)⟩
  obtain ⟨x,mx,nx⟩ := has
  have g := h.spareAfter mk cab vault good.guards mj mx nx
  rw [q.matrix] at edge
  have right := g.2 _ _ edge (RebuildMove.budSlot h.board.w j)
  have on : w.sets j i=true := inside
  have off : w.sets j (w.stalk j)=false := (h.escrow.stalk old).2.2
  have slot := right.resolve_left (fun e=>Bool.false_ne_true (off.symm.trans (e.trans on)))
  change i=(w.link j).1 ∨ i=(w.link j).2 at slot
  change i=w.tip j
  have sep := (h.escrow.own _ old _ old).mpr rfl
  unfold Books.tip;split <;> grind

theorem protectedAfter (cab : Cabinet s w)
    (q : SplitView h k mk desk name) : ProtectedLinks desk (forgetKey w k) := by
  intro j mj
  change SealedAt desk.shelf.M (w.sets j) (w.link j)
  rw [q.matrix]
  exact h.sealedAfter mk pay cab mj

#print axioms reserveAfter
#print axioms protectedAfter
end PortChart.Exit.Station
