import ForestFacing
import BoardRise
/-!
# Dormant rosters through arbitrarily many same-price edits

Only the real per-axis dormant arrays are retained; no future
trajectory or encoder for the successor is assumed. The selected
receiver may be a non-stem interior point of a multiport normal.
-/
namespace ForestLine.Executable.Desk
open Lean.Grind ParityPrice ParityCode ParityGuard ParityUnits ForestChain
variable {F P : Type} {a : Desk F P} {i j k x y r d t b : Nat}
  {mark : Nat → Option Nat} {pool : Nat → Roster} {p : Roster} {c : Cutout}

variable [Field F] [IntModule P] [LE P] {sc : Scalars P}

def Sleeping (a : Desk F P) (sc : Scalars P) (mark : Nat → Option Nat)
    (pool : Nat → Roster) : Prop :=
  ∀ y ∈ a.shelf.axes, a.s.g.role y = .idle →
    a.Resting sc (pool y) (a.s.g.block y) ∧ (pool y).site y ∧
      match mark (a.s.g.block y) with
      | none => a.Lone (a.s.g.block y)
      | some d => a.spareBud d ∧ d = (pool y).stem

theorem Resting.folded (h : a.Resting sc p k) (z : a.s.Plan c t b)
    (fresh : a.shelf.Fresh (a.tag c t b)) (out : ¬ a.s.activeKey c k) :
    (a.clip c t b).Resting sc p k := by
  refine ⟨h.apart,h.active,?_,?_⟩
  · intro i hi
    obtain ⟨m,n⟩ := h.live i hi
    exact ⟨(Shelf.axisRead (s:=a.shelf) (d:=a.tag c t b)).mpr (.inl m),
      (Book.oldAxis fresh m).2.trans ((z.keyOther out i).mpr n)⟩
  obtain ⟨n,L,N,Q⟩ := h.node
  let sub : ∀ i, a.s.Own k i → (a.s.fold c t b).Own k i :=
    fun i => (z.ownOld out i).mpr
  exact ⟨n.region sub,L,n.regionNormal sub N,n.regionPrice sub Q
    (fun i m => (Book.oldAxis fresh (h.live i (.inr ((L i).mp m))).1).1)
    (congrArg Neg.neg (Book.oldAxis fresh (h.live _ (.inl rfl)).1).1)⟩

theorem Sleeping.folded (h : a.Sleeping sc mark pool) (z : a.s.Plan c t b)
    (fresh : a.shelf.Fresh (a.tag c t b)) :
    (a.clip c t b).Sleeping sc (Response.fuse.next a c b mark) pool := by
  intro i m e
  obtain ⟨old,idle,out,key⟩ := LiveState.idleOrigin fresh m e
  obtain ⟨u,w,q⟩ := h i old idle
  rw [key]
  refine ⟨u.folded z fresh out,w,?_⟩
  simp only [Response.next,ite_eq_right (z.away out),ite_eq_right out]
  cases l : mark (a.s.g.block i) with
  | none => rw [l] at q; exact Lone.folded q z fresh out
  | some d => rw [l] at q; exact ⟨spareClip q.1 c t b,q.2⟩

theorem Sleeping.turned (h : a.Sleeping sc mark pool) (d r : Nat) :
    (a.swing d r).Sleeping sc mark pool := by
  intro i m e
  obtain ⟨u,w,q⟩ := h i m (LiveState.swingIdle e).1
  refine ⟨⟨u.apart,u.active,u.live,u.node⟩,w,?_⟩
  change match mark (a.s.g.block i) with
    | none => a.Lone (a.s.g.block i)
    | some d => a.spareBud d ∧ d = (pool i).stem
  exact q

omit [Field F] in
theorem Sleeping.woken (h : a.Sleeping sc mark pool) (p : Roster) (x y : Nat) :
    (a.wake p x y).Sleeping sc mark pool := by
  intro i m e
  have out : a.s.g.block i ≠ a.s.g.block y :=
    fun b => (Discovery.inside (p:=p) (x:=x) b).2.2 e
  obtain ⟨u,w,q⟩ := h i m ((Discovery.off (p:=p) (x:=x) out).1.symm.trans e)
  refine ⟨⟨u.apart,u.active,u.live,u.node⟩,w,?_⟩
  change match mark (a.s.g.block i) with
    | none => a.Lone (a.s.g.block i)
    | some d => a.spareBud d ∧ d = (pool i).stem
  exact q

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem Sleeping.applied {e : Response} (h : a.Sleeping sc mark pool) (v : a.LiveState sc)
    (f : Fork v.family x y c) (fresh : a.shelf.Fresh (a.tag c t b)) :
    (e.apply a c t b).Sleeping sc (e.next a c b mark) pool := by
  cases e with
  | fuse =>
    have z := v.book.plan (b:=v.family) rfl rfl f (v.free fresh)
    exact h.folded z fresh
  | swing d r => exact h.turned d r
  | scrub _ _ =>
    intro i m idle
    obtain ⟨u,w,q⟩ := h i m idle
    refine ⟨⟨u.apart,u.active,u.live,u.node⟩,w,?_⟩
    change match mark (a.s.g.block i) with
      | none => a.Lone (a.s.g.block i)
      | some d => a.spareBud d ∧ d = (pool i).stem
    exact q

#print axioms Resting.folded
#print axioms Sleeping.folded
#print axioms Sleeping.turned
#print axioms Sleeping.woken
#print axioms Sleeping.applied
end ForestLine.Executable.Desk
