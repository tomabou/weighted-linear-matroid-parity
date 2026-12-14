import PortLaunchRecordRun

/-! The two-word physical records cannot alias each other, the compacted
axes, the permanent signed bank or the slot map. Their values are the
exact paired scalar, not only the comparison order. -/
namespace PortLaunch.Records
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart PortController
open TensorBlocks (Table)
open StencilPort (header)
open ParityPrice (Lex)

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {t : Table} {D : Job F P} {x y : Ctrl F P} {i j : Nat}

def base (t : Table) (D : Job F P) := queueBase t D.u + D.N

theorem apart (t : Table) (D : Job F P) : 16+2*D.N ≤ queueBase t D.u := by
  have := StencilQuiet.low t
  unfold queueBase flags archive Job.N
  omega

theorem Frame.thin (r : Frame (base t D) D.N x y) :
    Window (queueBase t D.u) D.N x { y with value := x.value } :=
  ⟨fun _ a b => r.ix _ (by omega) (by unfold base;omega),r.field,rfl,r.result⟩

theorem Frame.prices (r : Frame (base t D) D.N x y) (s : Signed D x) :
    Signed D y := by
  have := apart t D
  intro k hk
  rw [r.val _ (by unfold Job.bank base;omega),r.val _ (by unfold Job.bank base;omega)]
  exact s k hk

variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem Frame.sorted (r : Frame (base t D) D.N x y) (h : Sorted t D x) : Sorted t D y := by
  have pos := apart t D
  have small := (room t D).2.2
  have w := r.thin
  have f := w.fresh h.fresh h.queue
  have len : (orderedR D).length+(orderedC D).length ≤ D.N := by
    obtain ⟨_,a,b⟩ := canonicalAxes D
    have eq := (partition D).length_eq
    rw [List.length_range,List.length_append] at eq
    rw [a.length_eq,b.length_eq,←eq]
    exact D.dim
  have endIx : y.index (header t+1) = x.index (header t+1) := w.top
  have hi := Nat.le_trans h.queue (Nat.le_of_eq endIx.symm)
  refine ⟨⟨r.prices h.fresh.signed,f.result,f.live,f.indexed,f.ptr,f.base,f.data⟩,
    ⟨⟨(w.archive h.archive).metadata.width,(w.archive h.archive).metadata.pairs,
      (w.archive h.archive).metadata.line,(w.archive h.archive).metadata.top,
      (w.archive h.archive).metadata.mate,(w.archive h.archive).metadata.rank⟩,
      (w.archive h.archive).flags,(w.archive h.archive).room⟩,hi,r.result.trans h.empty,?_,?_⟩
  · have a := h.input
    exact ⟨a.low,hi,(r.ix _ (.inr (by decide)) (by unfold base;omega)).trans a.first,
      (r.ix _ (.inr (by decide)) (by unfold base;omega)).trans a.middle,
      (r.ix _ (.inr (by decide)) (by unfold base;omega)).trans a.last,
      a.rows.copy (fun _ _ _ => r.ix _ (by omega) (by unfold base;omega)),
      a.cols.copy (fun _ _ _ => r.ix _ (by omega) (by unfold base;omega))⟩
  unfold origin
  rw [r.val _ (by unfold base;omega),r.val _ (by unfold base;omega)]
  exact h.time

structure Indexed (t : Table) (D : Job F P) (z : Ctrl F P) : Prop extends Sorted t D z where
  loaded : Loaded (base t D) D.N z

theorem writeAll (h : Sorted t D x) :
    ∃ y, Runs D.sc D.u cmd x y (fee D.N) ∧ Frame (base t D) D.N x y ∧ Indexed t D y := by
  have hw : x.index 1=D.N := h.start.buffer.live.factors.dim
  obtain ⟨y,v,r,k⟩ := run D.sc D.u hw h.input.first (room t D).2.2 (apart t D)
    (by unfold Job.N;omega)
  exact ⟨_,v,r,r.sorted h,k⟩

def Item (z : Ctrl F P) (q b i : Nat) (v : Lex P) : Prop :=
  z.index q=b+1 ∧ z.index (q+1)=i ∧
    (⟨z.value q,z.value (q+1)⟩ : Lex P)=v

theorem Indexed.read (h : Indexed t D y) (a : i ∈ (desk D.u D.sc t y).shelf.axes) :
    100 ≤ ptr (base t D) i ∧ ptr (base t D) i+1 < base t D + D.N ∧
    Item y (ptr (base t D) i) ((desk D.u D.sc t y).s.g.block i) i
      ((desk D.u D.sc t y).s.g.h i) := by
  rw [h.panel] at a
  simp only [ForestLine.Executable.Shelf.axes,ForestLine.Executable.Shelf.rows,
    ForestLine.Executable.Shelf.cols,List.append_nil] at a
  have sm := List.mem_range.mp ((partition D).mem_iff.mpr a)
  have := D.m
  have := D.positive
  have b : 2*i+1 < D.N := by unfold span at sm;unfold Job.N;omega
  have := apart t D
  refine ⟨by unfold ptr base Job.N;unfold Job.N at *;omega,
    by unfold ptr;omega,h.loaded.kind _ (by omega),h.loaded.name i b,?_⟩
  rw [h.loaded.main i (by omega),h.loaded.aux i b]
  rfl

theorem Indexed.injective (h : Indexed t D y) (a : i ∈ (desk D.u D.sc t y).shelf.axes)
    (b : j ∈ (desk D.u D.sc t y).shelf.axes) (ne : i ≠ j) :
    y.index (ptr (base t D) i+1) ≠ y.index (ptr (base t D) j+1) := by
  rw [(h.read a).2.2.2.1,(h.read b).2.2.2.1]
  exact ne

#print axioms apart
#print axioms Frame.thin
#print axioms Frame.prices
#print axioms Frame.sorted
#print axioms writeAll
#print axioms Indexed.read
#print axioms Indexed.injective

end PortLaunch.Records
