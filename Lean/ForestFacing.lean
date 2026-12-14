import ForestResponse

/-!
# Preservation of the active bud directory

The singleton exception records the entire physical block, not merely
a representative. Inactive labels are not used as evidence that a new
normal block is a singleton.
-/
namespace ForestLine.Executable.Desk
open Lean.Grind ParityPrice ParityCode ParityGuard ParityUnits
variable {F P : Type} {a : Desk F P} {i j k x y r d t b : Nat}
  {mark : Nat → Option Nat} {c : Cutout}

theorem realAxis (h : i ∈ a.shelf.B ++ a.shelf.N) : i ∈ a.shelf.axes := by
  rcases List.mem_append.mp h with m|m
  · exact List.mem_append_left _ (List.mem_append_left _ m)
  exact List.mem_append_right _ (List.mem_append_left _ m)

variable [Field F] [IntModule P] [LE P] {sc : Scalars P}

theorem spareClip (old : a.spareBud d) (c : Cutout) (t b : Nat) :
    (a.clip c t b).spareBud d := by
  unfold spareBud clip
  dsimp only
  rw [Shelf.applyClip]
  cases (a.tag c t b).stem with
  | none => exact old
  | some z =>
    dsimp only
    split <;> rcases old with m|m
    all_goals first | exact .inl (List.mem_cons_of_mem _ m) | exact .inr (List.mem_cons_of_mem _ m)

theorem freshBud (pr : a.s.before c = some r) (t b : Nat) :
    (a.clip c t b).spareBud b := by
  have e : (a.tag c t b).stem = some r := pr
  unfold spareBud clip
  dsimp only
  rw [Shelf.applyClip,e]
  dsimp only
  split
  · exact .inr List.mem_cons_self
  exact .inl List.mem_cons_self

theorem Lone.folded (L : a.Lone k) (z : a.s.Plan c t b)
    (fresh : a.shelf.Fresh (a.tag c t b)) (out : ¬ a.s.activeKey c k) :
    (a.clip c t b).Lone k := by
  obtain ⟨v,m,n,eq⟩ := L
  have keep : (a.clip c t b).shelf.B ++ (a.clip c t b).shelf.N = a.shelf.B ++ a.shelf.N :=
    by unfold clip; dsimp only; rw [(a.shelf.basis (a.tag c t b)).1,(a.shelf.basis (a.tag c t b)).2]
  refine ⟨v,keep.symm ▸ m,keep.symm ▸ n,?_⟩
  intro j hj
  change (a.s.fold c t b).g.block j = k ↔ _
  rcases (Shelf.axisRead (s:=a.shelf) (d:=a.tag c t b) (x:=j)).mp hj with old|new
  · rw [(Book.oldAxis fresh old).2,z.keyOther out,eq j old]
  have h : j = t ∨ j = b := new.2
  have off : j ∉ a.shelf.axes := fun old => (_root_.not_or.mpr (Shelf.freed fresh old)) h
  have no : ¬(j = v ∨ j = mate v) :=
    fun w => off (realAxis (a:=a) (w.elim (fun e => e.symm ▸ m) (fun e => e.symm ▸ n)))
  simp only [Book.fold,ite_eq_left h]
  exact iff_of_false (Ne.symm (z.away out)) no

theorem foldedReverse (v : a.LiveState sc) (z : a.s.Plan c t b)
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

theorem Facing.folded (live : a.Facing sc mark) (v : a.LiveState sc) (z : a.s.Plan c t b)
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
    exact .inr ⟨e,foldedReverse v z off q⟩

omit [Field F] in
theorem turnReverse {s : Book P} (rev : s.ReverseAt sc i) (ext : s.g.block i ≠ s.g.block d) :
    (s.reorient d).ReverseAt sc i := by
  obtain ⟨n,u⟩ := rev
  have gate : (s.reorient d).gate (s.g.block i) = s.gate (s.g.block i) := ite_eq_right ext
  refine ⟨n,?_,fun j => (Book.Turning.extAt ext j).trans (u.names j),u.ports,u.stem,
    ?_,u.price,u.normal⟩
  · change (s.prev (s.g.block i)).map _ ≠ none
    simpa using u.parent
  change n.live ((s.reorient d).gate (s.g.block i))
  rw [gate]
  exact u.entry

theorem Facing.turned (live : a.Facing sc mark) (h : mark (a.s.g.block d) = some d)
    (m : a.spareBud d) (r : Nat) : (a.swing d r).Facing sc mark := by
  intro i z mi p
  change (a.s.reorient d).g.role i = .plus at mi
  change (a.s.prev (a.s.g.block i)).map (a.s.redirect d) = some z at p
  change match mark (a.s.g.block i) with
    | none => a.Lone (a.s.g.block i)
    | some w => a.spareBud w ∧ ((a.s.reorient d).entry i = w ∨
        (w = i ∧ (a.s.reorient d).ReverseAt sc i))
  by_cases eq : a.s.g.block i = a.s.g.block d
  · rw [eq,h]
    exact ⟨m,.inl (ite_eq_left eq)⟩
  rw [Book.Turning.outside eq] at mi
  cases pr : a.s.prev (a.s.g.block i) with
  | none => simp [pr] at p
  | some w =>
    have old := live _ _ mi pr
    cases e : mark (a.s.g.block i) with
    | none => rw [e] at old; exact old
    | some w =>
      rw [e] at old
      obtain ⟨mem,alt⟩ := old
      refine ⟨mem,?_⟩
      rcases alt with g | ⟨g,u⟩
      · have p' : (a.s.reorient d).entry i = a.s.entry i := ite_eq_right eq
        exact .inl (p'.trans g)
      exact .inr ⟨g,turnReverse u eq⟩

omit [Field F] [IntModule P] [LE P] in
theorem swingRead (e : a.route mark c = .swing d r) :
    mark (a.s.g.block d) = some d := by
  unfold route at e
  split at e
  · cases h : mark (a.s.g.block c.neck) with
    | none => simp [h] at e
    | some z =>
      rw [h] at e
      by_cases t : z = c.neck
      · subst z
        simp only [↓reduceIte,Response.swing.injEq] at e
        rw [←e.1]
        exact h
      simp [t] at e
  contradiction

variable [DecidableEq F] [DecidableEq P] [LT P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P]

omit [DecidableEq F] [DecidableEq P] in
theorem Facing.applied {e : Response} (live : a.Facing sc mark) (v : a.LiveState sc)
    (f : Fork v.family x y c) (fresh : a.shelf.Fresh (a.tag c t b))
    (response : a.route mark c = e) (ok : a.Admissible sc c e) :
    (e.apply a c t b).Facing sc (e.next a c b mark) := by
  cases ok with
  | fuse _ =>
    have z := v.book.plan (b:=v.family) rfl rfl f (v.free fresh)
    exact live.folded v z fresh
  | swing _ _ bud => exact live.turned (swingRead response) bud _
  | scrub _ _ => exact live

theorem LiveState.facing (v : a.LiveState sc) (live : a.Facing sc mark)
    (h : a.meet = some (i,j)) (same : a.ancestorAt i = a.ancestorAt j) :
    (a.resolve mark i j).1.Facing sc (a.resolve mark i j).2 := by
  have f := v.forkRead h same
  exact live.applied v f (a.fresh _) rfl (v.routed live h f)

#print axioms realAxis
#print axioms spareClip
#print axioms freshBud
#print axioms Lone.folded
#print axioms foldedReverse
#print axioms Facing.folded
#print axioms turnReverse
#print axioms Facing.turned
#print axioms swingRead
#print axioms Facing.applied
#print axioms LiveState.facing
end ForestLine.Executable.Desk
