import PortArmNeck
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! A mark bit is the only owner word a paint may modify. The physical
invariant therefore applies without rebuilding either pointer layer. -/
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

variable {w : Cutout}

structure Scratch (T N : Nat) (x y : Ctrl F P) : Prop where
  same : ∀ i,i<11 ∨ (11<i ∧ i<18) ∨ 23<i → (∀ k,k<N→i≠owner T N k) → y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem Scratch.refl (T N : Nat) (x : Ctrl F P) : Scratch T N x x :=
  ⟨fun _ _ _=>rfl,rfl,rfl,rfl⟩
theorem Scratch.trans (f : Scratch T N x y) (g : Scratch T N y z) : Scratch T N x z :=
  ⟨fun _ l h=>(g.same _ l h).trans (f.same _ l h),g.field.trans f.field,g.val.trans f.val,
    g.res.trans f.res⟩

theorem Scratch.keep (f : Scratch T N x y) : Keep x y 11 23 T (limit T N) :=
  ⟨fun _ l b=>f.same _ (by omega) (by intro k m;unfold owner;unfold limit at b;omega),
    f.field,f.val,f.res⟩

theorem Scratch.directory (f : Scratch T N x y) (low : 36<T)
    (d : Directory T N x s) : Directory T N y s := by
  refine ⟨⟨d.slots.bounded,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · intro i m;rw [f.same _ (by unfold slot;omega)
      (by intro k h;unfold slot owner;omega),d.slots.addr i m]
  · intro i m;rw [f.same _ (by unfold slot;omega)
      (by intro k h;unfold slot owner;omega),d.slots.name i m]
  · intro i m;rw [f.same _ (by unfold owner;omega)
      (by intro k h;unfold owner;omega),d.links.prev i m]
  · intro i m;rw [f.same _ (by unfold owner;omega)
      (by intro k h;unfold owner;omega),d.links.gate i m]
  · intro i m;rw [f.same _ (by unfold owner;omega)
      (by intro k h;unfold owner;omega),d.links.name i m]

theorem Scratch.view (f : Scratch T N x y) (low : 36<T)
    (h : View T N x a b xs) (min : 12≤a) (mid : a≤b) (max : b≤17) : View T N y a b xs := by
  have hi := h.lo
  unfold limit at hi
  exact h.move (f.same _ (by omega) (by intro k m;unfold owner;omega))
    (f.same _ (by omega) (by intro k m;unfold owner;omega))
    (fun i l _=>f.same _ (by omega) (by intro k m;unfold owner;omega))

theorem Scratch.inlet (f : Scratch T N x y) (low : 36<T)
    (h : Inlet T N x s w) : Inlet T N y s w := by
  have e (j : Nat) (l : 24≤j) (a : j≤28) : y.index j=x.index j :=
    f.same _ (by omega) (by intro k m;unfold owner;omega)
  exact ⟨h.root,(e _ (by decide) (by decide)).trans h.leader,
    (e _ (by decide) (by decide)).trans h.previous,(e _ (by decide) (by decide)).trans h.parent,
    (e _ (by decide) (by decide)).trans h.gate⟩

def Ink (T N : Nat) (x y : Ctrl F P) (ks : List Nat) :=
  ∀ j,j<N→ y.index (owner T N j)=if j∈ks then 1 else x.index (owner T N j)

theorem Ink.concat (m : Ink T N x y xs) (n : Ink T N y z ys) :
    Ink T N x z (xs++ys) := by
  intro j h;rw [n _ h,m _ h]
  by_cases a : j∈xs <;> by_cases b : j∈ys <;> simp [a,b]

theorem Ink.change (m : Ink T N x y xs) (e : ∀ j,j∈xs↔j∈ys) : Ink T N x y ys :=
  fun j h=>by simp only [m _ h,e]

theorem Ink.move (m : Ink T N y z xs) (e : ∀ j,j<N→y.index (owner T N j)=x.index (owner T N j)) :
    Ink T N x z xs := fun j h=>by rw [m _ h,e _ h]

theorem Ink.start (m : Ink T N x y xs) (clear : Painted T N x []) : Painted T N y xs := by
  intro j h
  by_cases e : j∈xs <;> simp [m _ h,clear _ h,e]

theorem Scratch.fresh (T N : Nat) (h : Untouched x y 18 23) : Scratch T N x y :=
  ⟨fun _ l _=>h.same _ (by omega),h.field,h.val,h.res⟩

theorem Scratch.store (x : Ctrl F P) (T N p : Nat) (h : k<N) :
    Scratch T N x (setI x (owner T N k) p) :=
  ⟨fun _ _ f=>set_ne _ _ (f _ h),rfl,rfl,rfl⟩

theorem ink (x : Ctrl F P) (T N k : Nat) :
    Ink T N x (setI x (owner T N k) 1) [k] := by
  intro j h
  by_cases eq : j=k
  · subst j
    simp [set_eq]
  · simp [set_ne _ _ (show owner T N j≠owner T N k by unfold owner;omega),eq]

#print axioms Scratch.directory
#print axioms Ink.start
end Stack
end PortArm
