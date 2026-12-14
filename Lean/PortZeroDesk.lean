import PortZeroLoop
import PortRecordLaunch
import ForestDeskProbe
import ForestDeskSides

/-! Pointwise correspondence to the exact desk lookup. The choice
among senders is unique; among receivers it must follow the given
order. A missing same-side key is harmless because the matrix has
support only on physical row-column pairs. -/
namespace PortZero
open Lean.Grind ParityCode ParityMachine
open PortChart hiding key read
open PortChart.PriceBank (regs ptrs lex read)
open ParityPrice (Lex)
open FiveScanIndex (Tree items depth)
open PortIndexPhysical (Resident)
open PortDeadlineMerge (key)
open PortIndexThreshold (limit)
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
variable {F P : Type} {x y z : Ctrl F P} {i j k n m r : Nat}
  {t l q : Tree Nat Nat} {b : Nat→Nat}

open StencilPort (header)
open StencilRelink (Buffer)
open PortScanArena (Arena Protected)
open PortBill (physical)
open StencilStartup (directory)
open FiveBound (width)
open TensorBlocks (Table)
open FiveStore (Store eval)
variable {tab : Table} {s : Store F} {row : Bool} {R : Nat}
    {u : Input F P}

open ForestLine.Executable (Desk Shelf)
open PortLaunch.Records (ptr)
open ParityGuard (Role covered)
variable {p : Nat} {a : Desk F P}

def Eligible (a : Desk F P) (row : Bool) (i : Nat) :=
  a.s.g.role i=.plus ∧ a.s.g.pos i=row

def Side (a : Desk F P) (row : Bool) (i : Nat) :=
  if row then i∈a.shelf.rows else i∈a.shelf.cols

def Senders (a : Desk F P) (row : Bool) (p : Nat) (t : Tree Nat Nat) :=
  ∀ q, q∈items t ↔ ∃ i, Eligible a row i ∧ ptr p i=q

structure Encoding (s : Store F) (a : Desk F P) (x : Ctrl F P) (p : Nat) [Field F] : Prop where
  orient : a.Oriented
  size : ∀ i∈a.shelf.axes,100≤ptr p i
  tag : ∀ i∈a.shelf.axes, x.index (ptr p i)=a.s.g.block i+1
  slot : ∀ i∈a.shelf.axes, raw x (ptr p i)=i
  price : ∀ i∈a.shelf.axes, key x (ptr p i)=a.s.g.h i
  cell : ∀ i∈a.shelf.rows,∀ j∈a.shelf.cols, eval s i j=a.shelf.M i j

theorem side (o : a.Oriented) (m : i∈a.shelf.axes) (d : a.s.g.pos i=row) :
    Side a row i := by
  rcases List.mem_append.mp m with r|c
  · rw [←d,o.1 i r];exact r
  rw [←d,o.2 i c];exact c

variable [Field F] [DecidableEq F] [IntModule P] [DecidableEq P] [LE P] {sc : Scalars P}

def expected (a : Desk F P) (p j : Nat) : Outcome :=
  match a.sender j with
  | none => none
  | some i => if a.test (i,j)≠true ∨ a.s.g.block i=a.s.g.block j then none
    else some (ptr p i,ptr p j)

omit [Field F] [DecidableEq F] [LE P] in
theorem sent (h : a.sender j=some i) :
    a.s.g.role i=.plus ∧ a.s.g.h i= -a.s.g.h j := by
  have key := List.find?_some (show a.shelf.axes.find?
    (fun i => decide (a.s.g.role i = Role.plus ∧ a.s.g.h i = -a.s.g.h j)) = some i from h)
  exact of_decide_eq_true key

omit [IntModule P] [DecidableEq P] [LE P] in
theorem watches (h : Encoding s a x p) (v : a.shelf.Sparse)
    (l : Side a row i) (r : Side a (!row) j) :
    valAt (eval s) row i j=0 ↔ a.test (i,j)≠true := by
  cases row
  · change i∈a.shelf.cols at l
    change j∈a.shelf.rows at r
    have off : i∉a.shelf.rows := fun e=>Shelf.noCross v e l
    simp [valAt,h.cell j r i l,Desk.test,off]
  change i∈a.shelf.rows at l
  change j∈a.shelf.cols at r
  simp [valAt,h.cell i l j r,Desk.test,l]

omit [IntModule P] [DecidableEq P] [LE P] in
theorem opposite (o : a.Oriented) (v : a.shelf.Sparse) (r : Side a (!row) j)
    (hit : a.test (i,j)=true) : a.s.g.pos i=row := by
  rcases (Desk.contact v).mp hit with ij|ji
  · obtain ⟨l,c⟩ := v.2 _ _ ij
    cases row
    · exact False.elim (Shelf.noCross v r c)
    exact o.1 _ l
  obtain ⟨l,c⟩ := v.2 _ _ ji
  cases row
  · exact o.2 _ c
  exact False.elim (Shelf.noCross v l r)

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
theorem faithful (h : Encoding s a x p) (v : a.LiveState sc) (pool : Senders a row p t)
    (m : j∈a.shelf.axes) (r : Side a (!row) j) :
    Law s x row t (ptr p j) (expected a p j) := by
  intro q e
  rcases e with ⟨rfl,miss⟩|⟨lo,mem,eq⟩
  · simp only [answerAt,pair,↓reduceIte]
    cases y : a.sender j with
    | none => simp [expected,y]
    | some i =>
      by_cases hit : a.test (i,j)=true
      · obtain ⟨mi,price⟩ := sent y
        have member := (pool (ptr p i)).mpr ⟨i,⟨mi,opposite h.orient v.sparse r hit⟩,rfl⟩
        exact False.elim (miss _ member (by rw [h.price _ (v.live mi),h.price _ m,price]))
      simp [expected,y,hit]
  obtain ⟨i,⟨plus,loc⟩,rfl⟩ := (pool _).mp mem
  have mi := v.live plus
  rw [h.price _ mi,h.price _ m] at eq
  have got := (covered v.injectivePrice [] a.shelf.axes (by simp)).2 i mi plus
  have found : a.sender j=some i := by unfold Desk.sender;rw [←eq];exact got
  have ne : ptr p i≠0 := by omega
  simp only [expected,found,answerAt,ne,↓reduceIte,allow,h.slot _ mi,h.slot _ m,
    h.tag _ mi,h.tag _ m,Nat.add_right_cancel_iff,watches h v.sparse (side h.orient mi loc) r]
  split <;> simp only [pair,ne,↓reduceIte]

#print axioms faithful
end PortZero
