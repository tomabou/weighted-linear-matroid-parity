import ForestDirectLedger

/-!
# Deterministic routing of a common-root collision

Use a single visible bud address per nontrivial occupied normal
block. A missing address is permitted at a reached non-root only
when the entire block is one unwrapped original real line.
-/
namespace ForestLine.Executable
open Lean.Grind ParityPrice ParityCode ParityGuard ParityUnits ParitySenderTrack

namespace Fork
variable {Q : Type} {g : Frame Nat Nat Q} {u : Units g Nat}
  {c : Cutout} {i j : Nat}

theorem unaryEnds (f : Fork u i j c) (one : (c.keys g.block).length = 1) :
    (c.neck = i ∧ u.prev (g.block c.neck) = some j) ∨
    (c.neck = j ∧ u.prev (g.block c.neck) = some i) := by
  have n := f.nonempty
  have same : c.i = c.j := by
    apply Classical.byContradiction; intro ne
    simp only [Cutout.keys,ite_eq_right ne,List.length_cons,List.length_map,List.length_append,
      List.length_reverse] at one
    omega
  simp only [Cutout.keys,ite_eq_left same,List.length_map,List.length_append,List.length_reverse] at one
  have root := f.root.2.2
  rw [Cutout.parent,ite_eq_left same] at root
  have l := f.left
  have r := f.right
  by_cases h : c.xs = []
  · have m : c.ys.length = 1 := by rw [h,List.length_nil] at one; omega
    obtain ⟨y,e⟩ := List.length_eq_one_iff.mp m
    have he : c.neck = y := by simp [Cutout.neck,same,h,e]
    have eq : c.i = i := by rw [h] at l; cases l; rfl
    have last : y = j := by
      rw [e] at r
      cases r with
      | next _ _ t => cases t; rfl
    exact .inr ⟨he.trans last,root.trans (congrArg _ eq)⟩
  have p : c.xs.length ≠ 0 := fun e => h (List.length_eq_zero_iff.mp e)
  have m : c.xs.length = 1 := by omega
  have empty : c.ys = [] := List.length_eq_zero_iff.mp (by omega)
  obtain ⟨x,e⟩ := List.length_eq_one_iff.mp m
  have he : c.neck = x := by simp [Cutout.neck,same,e]
  have eq : c.j = j := by rw [empty] at r; cases r; rfl
  have last : x = i := by
    rw [e] at l
    cases l with
    | next _ _ t => cases t; rfl
  exact .inl ⟨he.trans last,root.trans (congrArg _ (same.trans eq))⟩
end Fork

namespace Desk
variable {F P : Type} {a : Desk F P} {i j d y r : Nat} {c : Cutout}
  {mark : Nat → Option Nat}

def Lone (a : Desk F P) (k : Nat) :=
  ∃ z, z ∈ a.shelf.B ++ a.shelf.N ∧ mate z ∈ a.shelf.B ++ a.shelf.N ∧
    ∀ i ∈ a.shelf.axes, a.s.g.block i = k ↔ i = z ∨ i = mate z

def spareBud (a : Desk F P) (d : Nat) := d ∈ a.shelf.D ∨ d ∈ a.shelf.E

inductive Response where
  | fuse
  | swing (d r : Nat)
  | scrub (y r : Nat)

def sendBack (a : Desk F P) (c : Cutout) :=
  (a.s.prev (a.s.g.block c.neck)).getD 0

def route (a : Desk F P) (mark : Nat → Option Nat) (c : Cutout) : Response :=
  if (c.keys a.s.g.block).length = 1 then
    match mark (a.s.g.block c.neck) with
    | none => .fuse
    | some d =>
      if d = c.neck then .swing c.neck (a.sendBack c)
      else .scrub c.neck (a.sendBack c)
  else .fuse

variable [Field F] [IntModule P] [LE P] {sc : Scalars P}

def Facing (a : Desk F P) (sc : Scalars P) (mark : Nat → Option Nat) : Prop :=
  ∀ i r, a.s.g.role i = .plus → a.s.prev (a.s.g.block i) = some r →
    match mark (a.s.g.block i) with
    | none => a.Lone (a.s.g.block i)
    | some d => a.spareBud d ∧
      (a.s.entry i = d ∨ (d = i ∧ a.s.ReverseAt sc i))

inductive Admissible (a : Desk F P) (sc : Scalars P) (c : Cutout) : Response → Prop
  | fuse (legal : 2 ≤ (c.keys a.s.g.block).length ∨
      ((c.keys a.s.g.block).length = 1 ∧ a.Lone (a.s.g.block c.neck))) :
      Admissible a sc c .fuse
  | swing {d r : Nat} (t : a.s.Turning sc d r) (hit : Touch a.shelf.M r d)
      (bud : a.spareBud d) : Admissible a sc c (.swing d r)
  | scrub {y r : Nat} (p : a.Direct y r) (bud : a.spareBud (a.s.entry y)) :
      Admissible a sc c (.scrub y r)

def Response.apply (e : Response) (a : Desk F P) (c : Cutout) (t b : Nat) : Desk F P :=
  match e with
  | .fuse => a.clip c t b
  | .swing d r => a.swing d r
  | .scrub y r => a.scrub y r

def Response.next (e : Response) (a : Desk F P) (c : Cutout) (b : Nat)
    (mark : Nat → Option Nat) (k : Nat) : Option Nat :=
  match e with
  | .fuse =>
    if k = a.s.tipKey c then (a.s.before c).map (fun _ => b)
    else if a.s.activeKey c k then none else mark k
  | _ => mark k

variable [DecidableEq F] [DecidableEq P]
  [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem LiveState.direct (v : a.LiveState sc) (h : a.meet = some (i,j))
    (f : Fork v.family i j c) (one : (c.keys a.s.g.block).length = 1) :
    a.Direct c.neck (a.sendBack c) := by
  obtain ⟨_,eq,hit⟩ := v.found h
  rcases f.unaryEnds one with ⟨x,s⟩|⟨x,s⟩
  · change a.s.prev _ = some _ at s
    rw [sendBack,s,Option.getD_some]
    exact ⟨f.root.1,s,by rw [x,AddCommMonoid.add_comm]; exact eq,by rw [x]; exact hit.symm⟩
  change a.s.prev _ = some _ at s
  rw [sendBack,s,Option.getD_some]
  exact ⟨f.root.1,s,by rw [x]; exact eq,by rw [x]; exact hit⟩

theorem LiveState.routed (v : a.LiveState sc) (live : a.Facing sc mark)
    (h : a.meet = some (i,j)) (f : Fork v.family i j c) :
    a.Admissible sc c (a.route mark c) := by
  unfold route
  split
  next one =>
    have p := v.direct h f one
    have face := live _ _ p.plus p.parent
    cases e : mark (a.s.g.block c.neck) with
    | none =>
      rw [e] at face
      exact .fuse (.inr ⟨one,face⟩)
    | some d =>
      rw [e] at face
      obtain ⟨m,u⟩ := face
      by_cases x : d = c.neck
      · subst d
        have rev := (u.resolve_left (Ne.symm (scrubDifferent v p))).2
        simp only [↓reduceIte]
        exact .swing ⟨v.book,rev,p.parent,p.tie⟩ p.hit m
      simp only [ite_eq_right x]
      have gate := u.resolve_right (fun q => x q.1)
      exact .scrub p (gate.symm ▸ m)
  next ne =>
    have n := f.positive
    exact .fuse (.inl (by omega))

variable {e : Response} {t b : Nat}

theorem Admissible.applied (route : a.Admissible sc c e) (v : a.LiveState sc) (o : a.Oriented)
    (h : a.meet = some (i,j)) (f : Fork v.family i j c) (fresh : a.shelf.Fresh (a.tag c t b)) :
    let s := e.apply a c t b
    s.LiveState sc ∧ s.Oriented ∧ s.meet = none ∧ s.quota < a.quota := by
  cases route with
  | fuse _ =>
    obtain ⟨w,z⟩ := v.clipped (u:=v.family) rfl rfl f h fresh
    exact ⟨w,v.oriented o (u:=v.family) rfl f fresh,z,
      v.clipDrop (u:=v.family) rfl rfl f h fresh⟩
  | swing q hit _ =>
    exact ⟨v.swung o q hit,swingSide o _ _,v.swingNoMeet o q hit,v.swingDrop o q hit⟩
  | scrub p _ =>
    exact ⟨scrubbed v o p,scrubSide o _ _,scrubNoMeet v o p,scrubDrop v o p⟩

omit [DecidableEq F] [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P]
    [OrderedAdd P] in
theorem Admissible.grounded {R : Type} {A : R → Nat → F} {rs : List R} {xs : List Nat}
    (route : a.Admissible sc c e) (v : a.LiveState sc) (o : a.Oriented)
    (g : a.shelf.Grounded A rs xs) (fresh : a.shelf.Fresh (a.tag c t b)) :
    (e.apply a c t b).shelf.Grounded A rs xs := by
  cases route with
  | fuse _ => exact g.extend fresh
  | swing q h m => exact v.swingGrounded o q h g m
  | scrub p m => exact scrubGrounded v o p g m

def resolve (a : Desk F P) (mark : Nat → Option Nat) (i j : Nat) :=
  let c := a.indexedFork i j
  let z := a.route mark c
  (z.apply a c a.vacant (a.vacant+1),z.next a c (a.vacant+1) mark)

theorem LiveState.resolved (v : a.LiveState sc) (o : a.Oriented) (live : a.Facing sc mark)
    (h : a.meet = some (i,j)) (same : a.ancestorAt i = a.ancestorAt j) :
    let s := (a.resolve mark i j).1
    s.LiveState sc ∧ s.Oriented ∧ s.meet = none ∧ s.quota < a.quota := by
  have f := v.forkRead h same
  exact (v.routed live h f).applied v o h f (a.fresh _)

#print axioms Fork.unaryEnds
#print axioms LiveState.direct
#print axioms LiveState.routed
#print axioms Admissible.applied
#print axioms Admissible.grounded
#print axioms LiveState.resolved
end Desk
end ForestLine.Executable
