import BoardOrder
import PortBitmapCompact
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Bridge from the two physical side maps to the actual Desk scan.
Only the winning time is invariant. No claim is made that a reordered
scan will choose the same representative among simultaneous winners. -/
namespace PortBitmapDesk
open Lean.Grind ForestLine.Executable ParityCode ParityPrice PortBitmap PortBitmapCompact
open PortLedger (UniqueIn)
open StencilRelink (Buffer)
open StencilPivotCursor (key)
open StencilPort (header)
open RollCode (Tape)
open FiveStore (Store eval)
open TensorBlocks (Table)

theorem canonical {N : Nat} {R C : List Nat} (h : UniqueIn (R++C) (List.range N)) :
    UniqueIn (order N R++order N C) (List.range N) ∧
      (order N R).Perm R ∧ (order N C).Perm C := by
  have small : PeelArray.bound N (R++C) := fun _ hi => List.mem_range.mp (h.2 hi)
  exact ⟨⟨distinct h.1 small,fun _ hi => List.mem_range.mpr (boundBoth N R C _ hi)⟩,pair h.1 small⟩

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] [OrderedAdd P] {a : Desk F P} {t : Table} {s : Store F} {x : Tape F}
  {N w D r p : Nat} (cap : Option (Lex P)) (sc : Scalars P)

theorem run (b : Buffer t s N w D x) (count : x.ix (key D N+3)=r)
    (le : r≤N) (ptr : p=key D N+8+r) (room : p+2*N≤x.ix (header t+1))
    (marked : Marked N p a.shelf.rows a.shelf.cols x)
    (sparse : a.shelf.Sparse) (small : PeelArray.bound N a.shelf.axes) :
    ∃ y, StencilCode.Runs (cmd t) x y (fee N) ∧
      Output t s N w D p a.shelf.rows a.shelf.cols x y ∧
      FiveScan.Support (a.ordered cap (order N a.shelf.rows) (order N a.shelf.cols)) ∧
      a.orderedTime cap (order N a.shelf.rows) (order N a.shelf.cols) sc=a.timed cap sc := by
  obtain ⟨y,run,o⟩ := PortBitmapCompact.run b count le ptr room marked
  have nd : (a.shelf.rows++a.shelf.cols).Nodup := sparse.1
  obtain ⟨r,c⟩ := pair nd small
  exact ⟨y,run,o,Desk.supported cap sparse r c,Desk.order_eq sparse r c⟩

#print axioms canonical
#print axioms run
end PortBitmapDesk
