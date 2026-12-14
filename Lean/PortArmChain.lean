import PortArmDirectory
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Certify actual pointer walks with no externally supplied depth or predecessor oracle. -/
namespace PortArm
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortChart.Replay (Untouched jumped hop hopRun)
open StencilPort (header)
open TensorBlocks (Table)
open PortBill (physical)
open PortScanArena (mark dynamic Stays Arena)
set_option maxHeartbeats 920000
set_option maxRecDepth 5000
variable {F P : Type} {x y z : Ctrl F P} {u : Input F P} {tab : Table}
  {N A B T L D t b i j p q k R : Nat} {f : Nat→Nat} {g : Nat→Bool}

open ForestLine.Executable (Book Desk Cutout trim)
namespace Stack
variable {s : Book P} {z₀ z₁ xs ys : List Nat} {E H V J a c d e h r : Nat}

inductive Rise (s : Book P) (N : Nat) : Nat→List Nat→Prop where
  | root {i : Nat} (small : i<N) (eq : s.prev (s.g.block i)=none) : Rise s N i [i]
  | next {i j : Nat} {xs : List Nat} (small : j<N) (eq : s.prev (s.g.block j)=some i)
      (prev : Rise s N i xs) : Rise s N j (xs++[j])

theorem Rise.bounded (u : Rise s N i xs) : ∀ j∈xs,j<N := by
  induction u with
  | root small _ => simpa using small
  | next small _ _ ih =>  
    intro j h
    rcases List.mem_append.mp h with m|m
    · exact ih _ m
    simp at m;omega

structure Journey (s : Book P) (N i : Nat) (xs : List Nat) : Prop where
  rise : Rise s N i xs
  size : xs.length≤N

open ParitySenderTrack
theorem extend {b : ParityUnits.Units s.g Nat}
    (prev : s.prev=b.prev) (fit : ∀ i,s.g.role i=.plus → i<N)
    (path : Way b i xs j) (head : Rise s N i ys) : Rise s N j (ys++xs) := by
  induction path generalizing ys with
  | last => simpa using head
  | @next v w ws x sw link _ ih =>
    have a : Rise s N w (ys++[w]) := .next (fit _ sw) (by rw [prev];exact link) head
    simpa using ih a

section
open Lean.Grind ParityPrice
variable [Field F] [IntModule P] [LE P] [LT P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P] {a : Desk F P} {sc : Scalars P}

theorem journey (v : a.LiveState sc) (hi : ∀ j∈a.shelf.axes,j<N) (m : a.s.g.role i=.plus) :
    Journey a.s N i ((a.trackAt i).1::(a.trackAt i).2) := by
  have fit (x : Nat) (h : a.s.g.role x=.plus) : x<N := hi _ (v.live h)
  rw [v.trackRead m]
  obtain ⟨root,path⟩ := generated v.family m
  have r := extend (s:=a.s) (b:=v.family) rfl fit path
    (.root (fit _ (start path)) root)
  refine ⟨r,?_⟩
  have sub : (track v.family i).1::(track v.family i).2 ⊆ List.range N :=
    fun {_} h => List.mem_range.mpr (r.bounded _ h)
  have h := ParityDefect.subset_bound (ForestLine.Executable.steps path) sub
  simpa using h
end

def Cells (T : Nat) (x : Ctrl F P) : Nat→List Nat→Prop
  | _, [] => True
  | B,i::is => x.index B=slot T i ∧ Cells T x (B+1) is

structure Pile (T : Nat) (x : Ctrl F P) (B E : Nat) (xs : List Nat) : Prop where
  len : B+xs.length=E
  cells : Cells T x B xs

theorem Pile.nil (T : Nat) (x : Ctrl F P) (B : Nat) : Pile T x B B [] := ⟨rfl,True.intro⟩

theorem Pile.pop (h : Pile T x B E (i::xs)) :
    x.index B=slot T i ∧ B<E ∧ Pile T x (B+1) E xs := by
  obtain ⟨len,data⟩ := h
  rw [List.length_cons] at len
  rw [Cells] at data
  exact ⟨data.1,by omega,by omega,data.2⟩

theorem Pile.move (h : Pile T x B E xs)
    (same : ∀ j,B≤j→j<E→y.index j=x.index j) : Pile T y B E xs := by
  induction xs generalizing B with
  | nil => exact ⟨h.len,True.intro⟩
  | cons i xs ih =>
    obtain ⟨head,lt,tail⟩ := h.pop
    exact ⟨h.len,(same _ (by omega) lt).trans head,(ih tail (fun j l b => same j (by omega) b)).cells⟩

theorem Pile.snoc (h : Pile T x B E xs) (last : x.index E=slot T i) :
    Pile T x B (E+1) (xs++[i]) := by
  have len := h.len
  refine ⟨by simp;omega,?_⟩
  induction xs generalizing B with
  | nil =>
    have eq : B=E := h.len
    exact ⟨eq ▸ last,True.intro⟩
  | cons a xs ih =>
    obtain ⟨head,_,tail⟩ := h.pop
    exact ⟨head,ih tail tail.len⟩

theorem Pile.last (h : Pile T x B E (xs++[i])) : x.index (E-1)=slot T i := by
  induction xs generalizing B with
  | nil =>
    have len := h.len
    simp at len
    rw [show E-1=B by omega]
    exact h.pop.1
  | cons _ _ ih => exact ih h.pop.2.2

#print axioms journey
#print axioms Pile.last
end Stack
end PortArm
