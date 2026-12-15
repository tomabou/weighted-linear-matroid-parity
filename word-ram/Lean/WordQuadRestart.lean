import WordQuadInit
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
  {l a : Log F P} {δ : Lex P} {xs : Legs}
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
variable {y : Ctrl F P} {D : Job F P} {T : TensorBlocks.Table}

theorem separation {Q : Nat→Lex P} (h : ∀ k, Quad sc ls (Q k)) (m : Nat→Nat→Bool)
    (L : List Nat) (i j : Nat) : Quad sc ls (sep m Q L i j) := by
  induction L with
  | nil => exact Quad.zero _ _
  | cons k L ih =>
    rw [sep]
    refine Quad.add ?_ ih
    split
    · exact Quad.zero _ _
    exact h k

theorem prices (p : Proposal F (Lex P))
    (a : ∀ i, Quad sc ls (p.a i)) (b : ∀ j, Quad sc ls (p.p j)) :
    Table sc ls (reserve p) := by
  have z (i : Nat) : Quad sc ls (p.copied i) := by
    unfold Proposal.copied
    dsimp only
    rw [ForestSquare.tabEq]
    split
    · exact a _
    split <;> exact (separation b _ _ _ _).sub (a _)
  refine ⟨?_,b⟩
  intro i
  change Quad sc ls (p.signed i)
  unfold Proposal.signed Proposal.prices ParityDecode.signed ParityPivotDual.col
  split <;> split
  · exact (z _).neg.neg
  · exact (z _).neg
  · exact (z _).neg
  exact z _

theorem Table.compact (h : Table sc ls w) (n : Nat) : Table sc ls (Compact.accounts n w) :=
  ⟨fun _ => h.raw _,fun _ => h.fee _⟩

variable {x y : Sheet F P} {D E : PortLedger.Record} {go : Rotor.Ready sc u x} {bs : List Bill}

theorem Safe.restart (pre : Safe sc u x) :
    Safe sc u (x.reenter sc u) := by
  have h : Table sc (List.range (grand u)) (reserve x.harvest.board) :=
    prices x.harvest.board pre.raw pre.fee
  have bank := h.compact (span u)
  exact ⟨bank,pre.origin,bank.price⟩

theorem Safe.phase (pre : Safe sc u x) (p : WordOrbit.Driven go D y E bs) :
    Safe sc u y ∧ Safe sc u (y.reenter sc u) :=
  ⟨pre.path p.path,(pre.path p.path).restart⟩

#print axioms prices
#print axioms Safe.restart
#print axioms Safe.phase
end WordRelative
