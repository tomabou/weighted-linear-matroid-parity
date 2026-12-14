import PortArmPaint
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Pointer and predecessor directory on the protected band.
For every raw slot i, owner(i) is always the CURRENT block. A clip
retargets every slot in both arms, including both newly created labels.
The old codes are not used as immutable owners in future sweeps. -/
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

open ForestLine.Executable (Book Cutout Desk)
variable {W : Type} {s : Book W} {c : Cutout}

def pointer (T : Nat) : Option Nat→Nat
  | none => 0
  | some k => slot T k

structure Slots (T N : Nat) (x : Ctrl F P) (f : Nat→Nat) : Prop where
  bounded : ∀ i,i<N→f i<N
  addr : ∀ i,i<N→x.index (slot T i)=owner T N (f i)
  name : ∀ i,i<N→x.index (slot T i+1)=i+1

structure Links (T N : Nat) (x : Ctrl F P) (s : Book W) : Prop where
  prev : ∀ k,k<N→x.index (owner T N k+1)=pointer T (s.prev k)
  gate : ∀ k,k<N→x.index (owner T N k+2)=s.gate k
  name : ∀ k,k<N→x.index (owner T N k+3)=k

structure Directory (T N : Nat) (x : Ctrl F P) (s : Book W) : Prop where
  slots : Slots T N x s.g.block
  links : Links T N x s

def Painted (T N : Nat) (x : Ctrl F P) (ks : List Nat) :=
  ∀ k,k<N→x.index (owner T N k)=(decide (k∈ks)).toNat

structure Marked (T N : Nat) (x : Ctrl F P) (s : Book W) (c : Cutout) : Prop where
  directory : Directory T N x s
  painted : Painted T N x (c.keys s.g.block)
  root : s.tipKey c<N
  leader : x.index 26=owner T N (s.tipKey c)
  previous : x.index 28=pointer T (s.before c)

theorem Directory.copy (h : Directory T N x s)
    (same : ∀ j,T≤j→j<limit T N→y.index j=x.index j) :
    Directory T N y s := by
  unfold limit at same
  refine ⟨⟨h.slots.bounded,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · intro i m;rw [same _ (by unfold slot;omega) (by unfold slot;omega),h.slots.addr i m]
  · intro i m;rw [same _ (by unfold slot;omega) (by unfold slot;omega),h.slots.name i m]
  · intro i m;rw [same _ (by unfold owner;omega) (by unfold owner;omega),h.links.prev i m]
  · intro i m;rw [same _ (by unfold owner;omega) (by unfold owner;omega),h.links.gate i m]
  · intro i m;rw [same _ (by unfold owner;omega) (by unfold owner;omega),h.links.name i m]

theorem Directory.stays (h : Directory (mark i R) (physical i) x s) (e : Stays i R x y) :
    Directory (mark i R) (physical i) y s := by
  have := PortScanArena.location i R
  exact h.copy (fun j l b=>e _ l (by unfold limit at b;omega))

theorem Marked.supply (h : Marked T N x s c) :
    Supply x T N (fun i=>owner T N (s.g.block i)) (fun i=>decide (s.g.block i∈c.keys s.g.block)) :=
  ⟨h.directory.slots.addr,fun _ _=>Nat.le_add_right _ _,fun i m=>
    h.painted _ (h.directory.slots.bounded i m)⟩

theorem bitEq (f : Nat→Nat) (ks : List Nat) (i t b : Nat) :
    flag i t b (decide (f i∈ks)) = decide (i≠t ∧ i≠b ∧ f i∈ks) := by
  by_cases a : i=t <;> by_cases d : i=b <;> simp [flag,a,d]

variable [IntModule W] [LE W]
theorem targetEq (T N : Nat) (s : Book W) (c : Cutout) (i t b : Nat) :
    target i t b (owner T N (s.tipKey c)) (owner T N (s.g.block i))
      (decide (s.g.block i∈c.keys s.g.block)) =
      owner T N ((s.fold c t b).g.block i) := by
  simp only [target,Book.fold,Cutout.fuse,Book.tipKey,decide_eq_true_eq]
  split <;> first | rfl | split <;> rfl

theorem foldedBound (h : Marked T N x s c) (t b : Nat) :
    ∀ i,i<N→(s.fold c t b).g.block i<N := by
  intro i hi
  have a := h.directory.slots.bounded i hi
  have l := h.root
  unfold Book.tipKey at l
  simp only [Book.fold,Book.tipKey,Cutout.fuse]
  split <;> first | exact l | split <;> assumption

#print axioms Marked.supply
#print axioms targetEq
#print axioms foldedBound
end PortArm
