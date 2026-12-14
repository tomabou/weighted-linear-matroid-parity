import ForestFork
import ParityFrontierRound

/-!
Measured progress of a computed fork. Only a direct parent collision
can require the one-bit rule. All other cases (including two distinct
outlets in a non-source) strictly decrease the count of block
representatives, regardless of which old branch touches a dummy.
-/
namespace ForestLine.Executable
open Lean.Grind ParityGuard ParitySenderTrack ParityExplore ParityBud
  ParityFrontier ParityFrontierRound ParityCode ParityCollision

variable {F P Q : Type} [Field F] [IntModule Q] [LE Q] [LT Q]
  {u : Input F P} {p q : Panel F Q} {A : List Nat} {c : Cutout} {x y : Nat}

def LandedBlocks (A : List Nat) (p : Panel F Q) :=
  ∀ i, p.g.role i = .plus → ∃ a ∈ A, p.g.block a = p.g.block i

structure Regroup (A : List Nat) (p q : Panel F Q) (c : Cutout) : Prop where
  real : ∀ i ∈ A, q.g.block i = c.fuse p.g.block i
  image : ∀ i, p.g.role i = .plus →
    ∃ j, q.g.role j = .plus ∧ q.g.block j = c.fuse p.g.block i

theorem Cutout.respect (c : Cutout) {f : Nat → Nat} {i j : Nat} (e : f i = f j) :
    c.fuse f i = c.fuse f j := by rw [fuse,fuse,e]

theorem Regroup.coarser (a : Regroup A p q c) (v : Valid u q) :
    Coarser A p q := by
  constructor
  · intro i hi j hj e
    rw [a.real i hi,a.real j hj]
    exact c.respect e
  intro i hi old
  simp only [reached,List.any_eq_true,decide_eq_true_eq] at old ⊢
  obtain ⟨z,_,sz,eq⟩ := old
  obtain ⟨j,sj,bj⟩ := a.image z sz
  exact ⟨j,v.live j sj,sj,bj.trans ((c.respect eq).trans (a.real i hi).symm)⟩

theorem Fork.witness (h : Fork p.units x y c) (live : LandedBlocks A p)
    {k : Nat} (m : k ∈ c.keys p.g.block) :
    ∃ a ∈ A, p.g.block a = k := by
  obtain ⟨z,sz,bz⟩ := h.points m
  obtain ⟨a,ma,ba⟩ := live _ sz
  exact ⟨a,ma,ba.trans bz⟩

theorem Fork.pair (h : Fork p.units x y c) (live : LandedBlocks A p)
    (n : (c.keys p.g.block).length ≠ 1) :
    ∃ a ∈ A, ∃ b ∈ A, Outside p.g a b ∧ c.fuse p.g.block a = c.fuse p.g.block b := by
  have pos := h.positive
  have nd := h.keys
  cases e : c.keys p.g.block with
  | nil => simp [e] at pos
  | cons i ks =>
    cases ks with
    | nil => simp [e] at n
    | cons j js =>
      rw [e] at nd
      have hi : i ∈ c.keys p.g.block := by simp [e]
      have hj : j ∈ c.keys p.g.block := by simp [e]
      obtain ⟨a,ma,ba⟩ := h.witness live hi
      obtain ⟨b,mb,bb⟩ := h.witness live hj
      refine ⟨a,ma,b,mb,?_,?_⟩
      · intro bad
        exact (List.nodup_cons.mp nd).1
          (List.mem_cons.mpr (.inl (ba.symm.trans (bad.trans bb))))
      rw [Cutout.fuse,Cutout.fuse,ba,bb,ite_eq_left hi,ite_eq_left hj]

theorem Fork.decrease (h : Fork p.units x y c) (live : LandedBlocks A p)
    (a : Regroup A p q c) (v : Valid u q) (nd : A.Nodup)
    (n : (c.keys p.g.block).length ≠ 1) : work q A < work p A := by
  obtain ⟨i,hi,j,hj,d,e⟩ := h.pair live n
  exact ParityFrontier.merge nd ⟨a.coarser v,i,hi,j,hj,rfl,rfl,by rwa [a.real i hi,a.real j hj]⟩ d

variable [DecidableEq F] [DecidableEq Q]

theorem Fork.fold (h : Fork p.units x y c) (live : LandedBlocks A p)
    (a : Regroup A p q c) (v : Valid u q)
    (clear : p.units.prev (p.g.block x) = some y ∨ p.units.prev (p.g.block y) = some x →
      meet q = none) : Fold A p q := by
  by_cases n : (c.keys p.g.block).length = 1
  · exact .clear (a.coarser v) (clear (h.adjacent.mpr n))
  obtain ⟨i,hi,j,hj,d,e⟩ := h.pair live n
  exact .union d ⟨a.coarser v,i,hi,j,hj,rfl,rfl,by rwa [a.real i hi,a.real j hj]⟩

theorem Fork.budget (h : Fork p.units x y c) (live : LandedBlocks A p)
    (a : Regroup A p q c) (v : Valid u q) (nd : A.Nodup)
    (hit : meet p = some (x,y))
    (clear : p.units.prev (p.g.block x) = some y ∨ p.units.prev (p.g.block y) = some x →
      meet q = none) : ParityFrontierRound.budget q A < ParityFrontierRound.budget p A :=
  ParityFrontierRound.merge nd hit (h.fold live a v clear)

#print axioms Cutout.respect
#print axioms Regroup.coarser
#print axioms Fork.witness
#print axioms Fork.pair
#print axioms Fork.decrease
#print axioms Fork.fold
#print axioms Fork.budget

end ForestLine.Executable
