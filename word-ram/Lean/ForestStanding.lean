import ForestSleeping
/-!
# Wake either a first real pair or a stored normal block

All orientation decisions are read from the old roster. Every old
external reversed block retains its own witness. A first discovery at
an interior port activates only the old normal's stem.
-/
namespace ForestLine.Executable.Desk
open Lean.Grind ParityPrice ParityCode ParityGuard ParityUnits ForestChain
variable {F P : Type} {a : Desk F P} {i j k x y z : Nat}
  {mark : Nat → Option Nat} {pool : Nat → Roster} {p : Roster}

variable [IntModule P] [LE P] {sc : Scalars P}

theorem outsideReverse (h : a.s.ReverseAt sc i) (ne : a.s.g.block i ≠ a.s.g.block y)
    (p : Roster) (x : Nat) : (a.s.wake p x y).ReverseAt sc i := by
  obtain ⟨n,u⟩ := h
  have off := Discovery.off (p:=p) (x:=x) ne
  unfold Book.ReverseAt
  change ∃ m, (a.s.wake p x y).Backward sc (a.s.g.block i) i m
  refine ⟨n,by rw [off.2.2.1]; exact u.parent,?_,?_,u.stem,?_,u.price,u.normal⟩
  · intro j
    rw [←u.names j]
    by_cases q : a.s.g.block j = a.s.g.block i
    · have ext : a.s.g.block j ≠ a.s.g.block y := fun e => ne (q.symm.trans e)
      rw [Book.At,Book.At,(Discovery.off (p:=p) (x:=x) ext).1]
      rfl
    exact iff_of_false (fun m => q m.2) (fun m => q m.2)
  · intro j
    rw [←u.ports j]
    by_cases q : a.s.g.block j = a.s.g.block i
    · have ext : a.s.g.block j ≠ a.s.g.block y := fun e => ne (q.symm.trans e)
      rw [Book.Exposed,Book.Exposed,(Discovery.off (p:=p) (x:=x) ext).2.1]
      rfl
    exact iff_of_false (fun m => q m.2) (fun m => q m.2)
  rw [off.2.2.2.1]
  exact u.entry

theorem restingReverse (u : a.Resting sc p (a.s.g.block y))
    (m : p.site y) (ne : y ≠ p.stem) (x : Nat) :
    (a.s.wake p x y).ReverseAt sc p.stem := by
  obtain ⟨n,L,N,Q⟩ := u.node
  have root := (u.live p.stem (.inl rfl)).2
  have names (j : Nat) : (a.s.wake p x y).At (a.s.g.block y) j ↔ p.send y j := by
    constructor
    · intro h; exact (Discovery.inside h.2).1.mp h.1
    intro h
    have eq := (u.live j (Roster.visible h)).2
    exact ⟨(Discovery.inside eq).1.mpr h,eq⟩
  have ports (j : Nat) : (a.s.wake p x y).Exposed (a.s.g.block y) j ↔ p.site j := by
    constructor
    · intro h; exact (Discovery.inside h.2).2.1.mp h.1
    intro h
    have eq := (u.live j h).2
    exact ⟨(Discovery.inside eq).2.1.mpr h,eq⟩
  change ∃ z, (a.s.wake p x y).Backward sc (a.s.g.block p.stem) p.stem z
  rw [root]
  refine ⟨n,by simp [Book.wake],?_,?_,(fun z => u.apart ((L _).mp z)),?_,Q,N⟩
  · intro i; rw [names,Roster.send,ite_eq_right ne]
  · intro i; rw [ports,Roster.site,L,or_comm]
  have gate : (a.s.wake p x y).gate (a.s.g.block y) = y := ite_eq_left rfl
  rw [gate,L]
  exact m.resolve_left ne

theorem Facing.woken (live : a.Facing sc mark) (h : a.Sleeping sc mark pool)
    (axis : y ∈ a.shelf.axes) (idle : a.s.g.role y = .idle) (x : Nat) :
    (a.wake (pool y) x y).Facing sc mark := by
  intro i r mi link
  change (a.s.wake (pool y) x y).g.role i = .plus at mi
  change (a.s.wake (pool y) x y).prev (a.s.g.block i) = some r at link
  change match mark (a.s.g.block i) with
    | none => a.Lone (a.s.g.block i)
    | some d => a.spareBud d ∧ ((a.s.wake (pool y) x y).entry i = d ∨
        (d = i ∧ (a.s.wake (pool y) x y).ReverseAt sc i))
  by_cases eq : a.s.g.block i = a.s.g.block y
  · obtain ⟨u,w,q⟩ := h y axis idle
    rw [eq]
    cases l : mark (a.s.g.block y) with
    | none => rw [l] at q; exact q
    | some d =>
      rw [l] at q
      obtain ⟨m,e⟩ := q
      subst d
      refine ⟨m,?_⟩
      by_cases g : y = (pool y).stem
      · have gate : (a.s.wake (pool y) x y).entry i = y := ite_eq_left eq
        exact .inl (gate.trans g)
      have z := (Discovery.inside (p:=pool y) (x:=x) eq).1.mp mi
      rw [Roster.send,ite_eq_right g] at z
      subst i
      exact .inr ⟨rfl,restingReverse u w g x⟩
  have off := Discovery.off (p:=pool y) (x:=x) eq
  have prev := live _ _ (off.1.symm.trans mi) (off.2.2.1.symm.trans link)
  cases l : mark (a.s.g.block i) with
  | none => rw [l] at prev; exact prev
  | some d =>
    rw [l] at prev
    obtain ⟨m,o⟩ := prev
    refine ⟨m,?_⟩
    rcases o with e|⟨e,q⟩
    · exact .inl (off.2.2.2.1.trans e)
    exact .inr ⟨e,outsideReverse q eq _ _⟩

variable [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem LiveState.awake (v : a.LiveState sc) (h : a.Sleeping sc mark pool)
    (live : a.Facing sc mark) (no : a.meet = none) (yes : a.discover = some (x,y)) :
    let b := a.wake (pool y) x y
    b.LiveState sc ∧ b.Facing sc mark ∧ b.Sleeping sc mark pool ∧ b.quota < a.quota := by
  obtain ⟨_,mx,idle,tie,hit⟩ := v.discovered yes
  have e : a.Discovery x y := ⟨mx,idle,hit,tie⟩
  have axis := e.real v
  obtain ⟨u,w,_⟩ := h y axis idle
  have b := v.wake (v.missed no) e u w
  refine ⟨b,live.woken h axis idle x,h.woken _ _ _,v.growDrop b yes ?_ ?_⟩
  · intro i mi
    obtain ⟨m,o⟩ := List.mem_filter.mp mi
    have off : a.s.g.block i ≠ a.s.g.block y :=
      fun q => (Discovery.inside (p:=pool y) (x:=x) q).2.2 (of_decide_eq_true o)
    have old := (Discovery.off (p:=pool y) (x:=x) off).1.symm.trans (of_decide_eq_true o)
    exact List.mem_filter.mpr ⟨m,decide_eq_true old⟩
  exact (Discovery.inside (a:=a) (p:=pool y) (x:=x) (i:=y) (y:=y) rfl).2.2

#print axioms outsideReverse
#print axioms restingReverse
#print axioms Facing.woken
#print axioms LiveState.awake
end ForestLine.Executable.Desk
