import PortLaneDirectory
import PortLaneSeries

/-! One book ties every actual lane's persistent tail to its pure
ordered list. Replacing the picked row updates both physical reads
and the stable overall stream with no rescanning. -/
namespace PortLaneBook
open Lean.Grind PortChart ParityCode PortDeadlineTree PortLaneHeads
open PortLaneLayout (record)
open PortDeadlineModel (HeapLayout)
open PortIndexFootprint (Safe)
open FiveScanIndex (Tree Good extract)
open ParityPrice (Lex)
set_option linter.unusedSectionVars false

variable {F P A : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] {x y : Ctrl F P}

structure Book (l : HeapLayout d) (base alloc : Nat)
    (rows : PortLaneHeads.Lanes (Lex P) A d) (trees : Route d → Tree Nat Nat)
    (names : Route d → Nat → Nat) (forbid : Route d → Nat) (oldHead : Route d → Option Nat)
    (fee : Route d → Nat → Lex P) (edge : Route d → Nat → A) (foot : Nat → Prop)
    (x : Ctrl F P) : Prop where
  layout : PortLaneLayout.Geometry l base x
  dir : PortLaneDirectory.Directory l base alloc trees names foot x
  heap : l.state x=rows.heads
  slot : ∀ r, rows.slot r=record base r
  series : ∀ r, rows.column r=PortLaneSeries.model (fee r) (edge r) (oldHead r) (names r) (forbid r) (trees r)
  good : ∀ r, Good (names r) (trees r)

theorem otherColumn (rows : PortLaneHeads.Lanes K A d) (r q : Route d) (neq : q≠r) :
    (rows.advance r).column q=rows.column q := by
  induction rows with
  | leaf i l => cases r; cases q; contradiction
  | fork a b ia ib =>
    cases r <;> cases q <;> simp only [Lanes.advance,Lanes.column]
    · exact ia _ _ (fun h => neq (congrArg Route.left h))
    · exact ib _ _ (fun h => neq (congrArg Route.right h))

theorem advancedColumn (rows : PortLaneHeads.Lanes K A d) (r : Route d) :
    (rows.advance r).column r=(rows.column r).tail := by
  induction rows with
  | leaf i l => cases r; rfl
  | fork a b ia ib =>
    cases r with
    | left q => exact ia q
    | right q => exact ib q

theorem advancedSlot (rows : PortLaneHeads.Lanes K A d) (r q : Route d) :
    (rows.advance r).slot q=rows.slot q := by
  induction rows with
  | leaf i l => cases r;cases q;rfl
  | fork a b ia ib => cases r <;> cases q <;> simp [Lanes.advance,Lanes.slot,ia,ib]

theorem step {l : HeapLayout d} {base alloc sender lane shift : Nat} {r : Route d} {old : Nat}
    {rows : PortLaneHeads.Lanes (Lex P) A d} {trees : Route d → Tree Nat Nat}
    {names : Route d → Nat → Nat} {forbid : Route d → Nat} {oldHead : Route d → Option Nat}
    {fee : Route d → Nat → Lex P} {edge : Route d → Nat → A} {foot : Nat → Prop}
    {mode : Bool}
    (b : Book l base alloc rows trees names forbid oldHead fee edge foot x)
    (stored : x.index lane=record base r) (prior : oldHead r=some old)
    (scoreEq : ∀ j, (extract (names r) (forbid r) (trees r)).1=some j →
      fee r j=PortIndexPacket.deadline x (x.index sender) j mode)
    (done : PortLaneAdvance.Done x y l r (trees r) (names r) alloc (forbid r) sender lane mode)
    (fresh : Safe foot (alloc+shift) (names r) y.index (extract (names r) (forbid r) (trees r)).2
      (y.index (x.index lane+4))) :
    Book l base (alloc+shift) (rows.advance r)
      (PortLaneDirectory.replaceAt trees r (extract (names r) (forbid r) (trees r)).2)
      names forbid (fun q => if q=r then (extract (names r) (forbid r) (trees r)).1 else oldHead q)
      fee edge foot y := by
  have tree : l.state y=(rows.advance r).heads := by
    rw [done.heap,b.heap,Lanes.advanceHeads,b.series,prior,b.slot,←stored]
    unfold PortLaneSeries.model
    simp only [Option.toList_some,List.cons_append,List.nil_append,List.map_cons,List.tail_cons]
    rw [PortLaneSeries.nextHead (fee r) (edge r) (names r) (forbid r) (trees r) (b.good r)]
    cases select : (extract (names r) (forbid r) (trees r)).1 with
    | none => rfl
    | some j => simp [scoreEq j select]
  have slots : PortLaneLayout.Geometry l base y := by
    apply PortLaneLayout.slots_stable b.layout r
      ((extract (names r) (forbid r) (trees r)).1.map fun j => fee r j)
    rw [done.heap,Option.map_map]
    cases eq : (extract (names r) (forbid r) (trees r)).1 with
    | none => rfl
    | some j => simp [Function.comp_def,scoreEq j eq,stored]
  refine ⟨slots,PortLaneDirectory.next b.dir stored done fresh,tree,
    fun q => (advancedSlot rows r q).trans (b.slot q),?_,?_⟩
  · intro q
    by_cases hit : q=r
    · subst q
      rw [advancedColumn,b.series,prior,PortLaneSeries.popModel _ _ _ _ _ _ (b.good r)]
      simp [PortLaneDirectory.replaceAt]
    · rw [otherColumn rows r q hit,b.series]
      simp [hit,PortLaneDirectory.replaceAt]
  · intro q
    by_cases hit : q=r
    · subst q
      simpa [PortLaneDirectory.replaceAt] using (FiveScanIndex.popped (names r) (forbid r) (b.good r)).1
    · simpa [PortLaneDirectory.replaceAt,hit] using b.good q

theorem transport {l : HeapLayout d} {base alloc : Nat}
    {rows : PortLaneHeads.Lanes (Lex P) A d} {trees : Route d → Tree Nat Nat}
    {names : Route d → Nat → Nat} {forbid : Route d → Nat} {oldHead : Route d → Option Nat}
    {fee : Route d → Nat → Lex P} {edge : Route d → Nat → A} {foot : Nat → Prop}
    (b : Book l base alloc rows trees names forbid oldHead fee edge foot x)
    (heap : ∀ i∈l.cells, y.index i=x.index i)
    (recordPtr : ∀ (q : Route d), y.index (record base q+4)=x.index (record base q+4))
    (allWords : ∀ i, foot i → y.index i=x.index i)
    (weight : y.value=x.value) :
    Book l base alloc rows trees names forbid oldHead fee edge foot y := by
  have entire : l.state y=l.state x := l.state_same (fun i hi => by
    simp [PortDeadlineMerge.cell,PortDeadlineMerge.key,heap i hi,weight])
  refine ⟨⟨b.layout.high,?_,entire ▸ b.layout.valid⟩,?_,entire.trans b.heap,b.slot,b.series,b.good⟩
  · intro r; rw [heap _ (l.slot_mem r)];exact b.layout.slots r
  · refine ⟨b.dir.start,b.dir.heapBefore,b.dir.recordBefore,?_,b.dir.clean⟩
    intro r
    rw [recordPtr r]
    exact (b.dir.cursor r).transport (Nat.le_refl _) (fun i _ _ => allWords i) (fun _ => id)

#print axioms transport
#print axioms step
end PortLaneBook
