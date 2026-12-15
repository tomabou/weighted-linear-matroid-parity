import BoardMounted
/-!
Specialization of the fold laws for the determinant corner.
The stronger exclusion of all gate contacts is not presumed.
-/
namespace ForestLine.Executable.Desk
open Lean.Grind ParityPrice ParityCode ParityGuard ParityUnits
variable {F P : Type} {a : Desk F P} {i j k x y r d t b : Nat}
  {mark : Nat → Option Nat} {c : Cutout}

variable [Field F] [IntModule P] [LE P] {sc : Scalars P}
theorem looseReverse (v : a.Unsealed sc) (z : a.s.Plan c t b)
    (out : ¬ a.s.activeKey c (a.s.g.block i)) (rev : a.s.ReverseAt sc i) :
    (a.s.fold c t b).ReverseAt sc i := by
  obtain ⟨n,u⟩ := rev
  have label := v.book.candidate ((u.names i).mpr rfl).1
  have before : (a.s.fold c t b).prev (a.s.g.block i) = a.s.prev (a.s.g.block i) :=
    ite_eq_right (z.away out)
  have gate : (a.s.fold c t b).gate (a.s.g.block i) = a.s.gate (a.s.g.block i) :=
    ite_eq_right (z.away out)
  let sub : ∀ j, a.s.Own (a.s.g.block i) j → (a.s.fold c t b).Own (a.s.g.block i) j :=
    fun j => (z.ownOld out j).mpr
  unfold Book.ReverseAt
  rw [z.oldKey label,show c.fuse a.s.g.block i = a.s.g.block i from (z.keyOther out i).mpr rfl]
  refine ⟨n.region sub,by rw [before]; exact u.parent,
    fun j => (z.atOld v.book out j).trans (u.names _),?_,u.stem,?_,?_,n.regionNormal sub u.normal⟩
  · intro j
    exact (z.oldPorts out j).trans (u.ports j)
  · rw [gate]; exact u.entry
  exact n.regionPrice sub u.price
    (fun j w => z.oldHeight ((u.ports j).mpr (.inl w)).1)
    (congrArg Neg.neg (z.oldHeight label))

theorem Facing.latched (live : a.Facing sc mark) (v : a.Unsealed sc) (z : a.s.Plan c t b)
    (fresh : a.shelf.Fresh (a.tag c t b)) :
    (a.clip c t b).Facing sc (Response.fuse.next a c b mark) := by
  intro i r mi pr
  change (a.s.fold c t b).g.role i = .plus at mi
  change (a.s.fold c t b).prev ((a.s.fold c t b).g.block i) = some r at pr
  change match Response.fuse.next a c b mark ((a.s.fold c t b).g.block i) with
    | none => (a.clip c t b).Lone ((a.s.fold c t b).g.block i)
    | some d => (a.clip c t b).spareBud d ∧ ((a.s.fold c t b).entry i = d ∨
        (d = i ∧ (a.s.fold c t b).ReverseAt sc i))
  rcases z.remains mi v.book with e|out
  · have gate : (a.s.fold c t b).entry i = b := ite_eq_left e
    have p : a.s.before c = some r := (ite_eq_left e :
      (a.s.fold c t b).prev ((a.s.fold c t b).g.block i) = _).symm.trans pr
    simp only [Response.next,ite_eq_left e,p,Option.map_some]
    exact ⟨freshBud p t b,.inl gate⟩
  have old := (z.atOld v.book out i).mp ⟨mi,rfl⟩
  have prev : a.s.prev (a.s.g.block i) = some r := by
    rw [old.2]; exact (ite_eq_right (z.away out) :
      (a.s.fold c t b).prev ((a.s.fold c t b).g.block i) = _).symm.trans pr
  have h := live _ _ old.1 prev
  have gl : (a.s.fold c t b).entry i = a.s.entry i := by
    unfold Book.entry
    rw [old.2]
    exact ite_eq_right (z.away out)
  have off : ¬a.s.activeKey c (a.s.g.block i) := old.2.symm ▸ out
  simp only [Response.next,ite_eq_right (z.away off),ite_eq_right off,←old.2]
  cases l : mark (a.s.g.block i) with
  | none =>
    rw [l] at h
    exact Lone.folded h z fresh off
  | some d =>
    rw [l] at h
    obtain ⟨m,o⟩ := h
    refine ⟨spareClip m c t b,?_⟩
    rcases o with e|⟨e,q⟩
    · exact .inl (gl.trans e)
    exact .inr ⟨e,looseReverse v z off q⟩

#print axioms looseReverse
#print axioms Facing.latched
end ForestLine.Executable.Desk

namespace ForestLine.Executable.Desk
open Lean.Grind ParityPrice ParityCode ParityGuard ParityUnits
variable {F P : Type} {a : Desk F P} {c : Cutout} {x y i r z t d : Nat}

variable [Field F]
variable [IntModule P] [LE P] {sc : Scalars P}
  {u : Units a.s.g Nat}
theorem Unsealed.oriented (v : a.Unsealed sc) (o : a.Oriented)
    (prev : u.prev = a.s.prev) (f : Fork u x y c) (fresh : a.shelf.Fresh (a.tag c t d)) :
    (a.clip c t d).Oriented := by
  let b := a.s.fold c t d
  have rows : ∀ i ∈ a.shelf.rows, b.g.pos i = true :=
    fun i hi => (sideKept fresh (List.mem_append_left _ hi)).trans (o.1 i hi)
  have cols : ∀ i ∈ a.shelf.cols, b.g.pos i = false :=
    fun i hi => (sideKept fresh (List.mem_append_right _ hi)).trans (o.2 i hi)
  have row (r : Nat) (v : b.g.pos r = true) : ∀ i ∈ a.shelf.B ++ r::a.shelf.D,
      b.g.pos i = true := by
    intro i m
    rcases List.mem_append.mp m with z|z
    · exact rows _ (List.mem_append_left _ z)
    rcases List.mem_cons.mp z with rfl|z
    · exact v
    exact rows _ (List.mem_append_right _ z)
  have col (r : Nat) (v : b.g.pos r = false) : ∀ i ∈ a.shelf.N ++ r::a.shelf.E,
      b.g.pos i = false := by
    intro i m
    rcases List.mem_append.mp m with z|z
    · exact cols _ (List.mem_append_left _ z)
    rcases List.mem_cons.mp z with rfl|z
    · exact v
    exact cols _ (List.mem_append_right _ z)
  change (∀ i ∈ (a.shelf.applyClip (a.tag c t d)).rows, b.g.pos i = true) ∧
    (∀ i ∈ (a.shelf.applyClip (a.tag c t d)).cols, b.g.pos i = false)
  rw [Shelf.applyClip]
  cases st : (a.tag c t d).stem with
  | none => exact ⟨rows,cols⟩
  | some r =>
    obtain ⟨p,q⟩ := newSides fresh (z:=r) st
    dsimp only
    split
    next hr =>
      rw [o.1 _ hr] at p q
      exact ⟨row t p,col d q⟩
    next hr =>
      have edge := (v.oldStem prev f (z:=r) st).2.2
      have hc := (List.mem_append.mp (Shelf.places v.sparse edge).1).resolve_left hr
      rw [o.2 _ hc] at p q
      exact ⟨row d q,col t p⟩

#print axioms Unsealed.oriented
end ForestLine.Executable.Desk
