import BoardDoubleDrop
import BoardSignedCash
import PortChartPositionCarry
/-! A zero-price retirement does not invent exterior support of a surviving
cut. A surviving nonzero Schur entry was already nonzero or factors
through an old exterior column or row. Both removed coordinates are
outside the smaller cabin; the proof uses neither a nonzero pivot
hypothesis nor absence of tied events. -/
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
local notation "Prior" => (l.before (h.shiftBoard δ) δ)
local notation "Key" => (splitKey u w k)
local notation "Pack" => (splitPool u w k routes)
open RebuildGeometry (slot)

open Reopen.Gauge (Settled ancestorPay start place exposed)
open Reopen (H cabin headKey)
open ParityShieldPort (depth)
open ForestChain
open ForestLine (coeff)
variable {z x : Nat}

open Reopen.Gauge (Positioned PositionedAll PositionFrame Docket)
open Reopen.Gauge.Heritage (Child)
open Reopen.Gauge.Spine (depths)
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
variable {a0 : ForestLine.Executable.Shelf F}

include h mk pay

theorem removedOutside (mj : j∈w.cs.erase k) (slot : RebuildGeometry.slot h.board.w k i) :
    cabin w j i=false := by
  have blank := (h.escrow.marks _ _ (h.flag mk pay).1).2.2 j (List.mem_of_mem_erase mj)
  have off : w.sets j i=false := (RebuildLimbs.sameSide (w:=h.board.w) (List.mem_of_mem_erase mj)
    mk (h.escrow.unique.mem_erase_iff.mp mj).1 slot (RebuildMove.budSlot _ _)).trans blank
  have ne : i≠Reopen.bud w j := by
    intro eq
    change i=bud h.board.w j at eq
    exact RebuildGateGeometry.notOwn (w:=h.board.w) mk (List.mem_of_mem_erase mj)
      (h.escrow.unique.mem_erase_iff.mp mj).1 (RebuildMove.budSlot h.board.w j) (eq ▸ slot)
  simp [cabin,off,ne]

theorem exposureAfter (mj : j∈w.cs.erase k) (matrix : a0.M=(retired h.board k mk).M)
    (ex : exposed a0 (forgetKey w k) j i) : exposed s.desk.shelf w j i := by
  obtain ⟨x,out,touch⟩ := ex
  by_cases old : Touch h.board.M i x
  · exact ⟨x,out,old⟩
  rw [matrix] at touch
  rcases touch with hit|hit
  · have yes := supported (s:=h.board) mk _ _ hit
    have q : (retired h.board k mk).M i x =
        schur h.board.M (R h.board k) (C h.board k) i x :=
      ite_eq_left (show i∈shorter h.board.w k ∧ x∈shorter h.board.w k from yes)
    have ne : schur h.board.M (R h.board k) (C h.board k) i x ≠ h.board.M i x :=
      fun eq=>old (.inl (fun z=>hit (q.trans (eq.trans z))))
    exact ⟨C h.board k,h.removedOutside mk pay mj (.inr rfl),.inl (RebuildGraftDual.changed ne).1⟩
  have yes := supported (s:=h.board) mk _ _ hit
  have q : (retired h.board k mk).M x i =
      schur h.board.M (R h.board k) (C h.board k) x i :=
    ite_eq_left (show x∈shorter h.board.w k ∧ i∈shorter h.board.w k from yes)
  have ne : schur h.board.M (R h.board k) (C h.board k) x i ≠ h.board.M x i :=
    fun eq=>old (.inr (fun z=>hit (q.trans (eq.trans z))))
  exact ⟨R h.board k,h.removedOutside mk pay mj (.inl rfl),.inr (RebuildGraftDual.changed ne).2⟩

theorem notBelowAfter (mj : j∈w.cs.erase k) : ¬ Below w.sets k j := by
  intro sub
  exact Bool.false_ne_true ((h.atTip mk pay mj).symm.trans (sub _ (h.escrow.tipData mk).2))

theorem childAfter (mj : j∈w.cs.erase k) : Reopen.Gauge.Heritage.Child (forgetKey w k) i j ↔ Reopen.Gauge.Heritage.Child w i j := by
  constructor
  · intro c
    refine ⟨List.mem_of_mem_erase c.key,c.ne,c.below,?_⟩
    intro b mb inner outer
    by_cases e : b=k
    · subst b; exact False.elim (h.notBelowAfter mk pay mj outer)
    exact c.direct _ (h.escrow.unique.mem_erase_iff.mpr ⟨e,mb⟩) inner outer
  intro c
  have ne : i≠k := by
    intro eq; subst i; exact h.notBelowAfter mk pay mj c.below
  exact ⟨h.escrow.unique.mem_erase_iff.mpr ⟨ne,c.key⟩,c.ne,c.below,
    fun b mb i o=>c.direct _ (List.mem_of_mem_erase mb) i o⟩

omit h mk pay in
theorem eraseDepth (zero : w.q k=0) (i : Nat) :
    depth w.sets w.q (w.cs.erase k) i=depth w.sets w.q w.cs i := by
  suffices ∀ L:List Nat,depth w.sets w.q (L.erase k) i=depth w.sets w.q L i from this _
  intro L
  induction L with
  | nil => rfl
  | cons a L ih =>
    by_cases eq : a=k
    · subst a
      rw [List.erase_cons_head,depth,zero]
      split <;> grind
    rw [List.erase_cons_tail (by simpa using eq),depth,depth,ih]

theorem frameAfter (mj : j∈w.cs.erase k) (zero : w.q k=0)
    (matrix : a0.M=(retired h.board k mk).M) (basis : a0.B=s.desk.shelf.B) :
    PositionFrame u s.desk.shelf a0 w (forgetKey w k) j := by
  refine ⟨basis,rfl,fun _=>h.childAfter mk pay mj,fun _ _=>rfl,rfl,fun _ _=>rfl,
    fun _ _ _=>rfl,?_,fun _ _=>h.exposureAfter mk pay mj matrix⟩
  intro x _
  unfold Reopen.Gauge.start H ancestorPay ParityProgressWitness.height
  simp only [forgetKey,Reopen.bud,eraseDepth zero]
  all_goals rfl

variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
theorem positionedAfter (zero : w.q k=0)
    (matrix : a0.M=(retired h.board k mk).M) (basis : a0.B=s.desk.shelf.B)
    (prior : PositionedAll sc u s.desk.shelf w) :
    PositionedAll sc u a0 (forgetKey w k) := by
  intro j mj
  obtain ⟨z,p⟩ := prior j (List.mem_of_mem_erase mj)
  exact ⟨z,p.transport (h.frameAfter mk pay mj zero matrix basis)⟩

#print axioms frameAfter
#print axioms positionedAfter
end PortChart.Exit.Station
