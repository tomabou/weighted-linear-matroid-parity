import BoardArms
import BoardUniform
/-!
The arm is executed by a linear fold of the same wake operator used on
ordinary discoveries. Per-book indexing by fresh *block* numbers is
logical only: no physical row or column is allocated by this fold.
-/
namespace BoardCalendar.Log
open Lean.Grind ParityCode ParityGuard ParityPrice ForestLine.Executable BoardWalk
open ForestLine (Touch)
variable {F P : Type} {s z : Log F P} {q : Tiles} {pool : Nat → Roster}
  {r d e p i j level u off k : Nat} {xs : Legs}

def cascade (q : Tiles) (pool : Nat → Roster) : Log F P → Nat → Legs → Log F P
  | s, _, [] => s
  | s, r, (i,j)::tail => cascade q pool (s.wake (pool (q.key i)) r i) j tail

def Named (s : Log F P) (q : Tiles) (off : Nat) :=
  ∀ x ∈ q.cells, x ≠ q.t → s.desk.s.g.block x = off + q.key x

def Vacant (s : Log F P) (q : Tiles) (off : Nat) (xs : Legs) :=
  ∀ k ∈ keys q.key xs, ∀ i, s.desk.s.g.role i = .plus → s.desk.s.g.block i ≠ off+k

def Rest (s : Log F P) (xs : Legs) :=
  ∀ i j, (i,j) ∈ xs → s.desk.s.g.role i = .idle

structure Fixed (s z : Log F P) (i : Nat) : Prop where
  block : z.desk.s.g.block i = s.desk.s.g.block i
  role : z.desk.s.g.role i = s.desk.s.g.role i
  named : z.desk.s.candidate i = s.desk.s.candidate i
  parent : z.desk.s.prev (z.desk.s.g.block i) = s.desk.s.prev (s.desk.s.g.block i)
  gate : z.desk.s.gate (z.desk.s.g.block i) = s.desk.s.gate (s.desk.s.g.block i)
  level : z.desk.s.depth (z.desk.s.g.block i) = s.desk.s.depth (s.desk.s.g.block i)

theorem Fixed.trans {w : Log F P} (a : Fixed s z i) (b : Fixed z w i) : Fixed s w i :=
  ⟨b.block.trans a.block,b.role.trans a.role,b.named.trans a.named,b.parent.trans a.parent,
   b.gate.trans a.gate,b.level.trans a.level⟩

def Within (s : Log F P) (q : Tiles) (off : Nat) (xs : Legs) :=
  ∀ i j, (i,j) ∈ xs → s.desk.s.g.block i = off + q.key i

theorem fixed (loc : s.Within q off xs)
    (outside : ∀ k ∈ keys q.key xs, s.desk.s.g.block i ≠ off+k) :
    Fixed s (cascade q pool s r xs) i := by
  induction xs generalizing r s with
  | nil => exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  | cons h t ih =>
    obtain ⟨x,y⟩ := h
    let a := s.wake (pool (q.key x)) r x
    have ne : s.desk.s.g.block i ≠ s.desk.s.g.block x :=
      fun e => outside _ List.mem_cons_self (e.trans (loc _ _ List.mem_cons_self))
    obtain ⟨role,cand,prev,gate,depth⟩ := Desk.Discovery.off (a:=s.desk)
      (x:=r) (p:=pool (q.key x)) ne
    have same : Fixed s a i := ⟨rfl,role,cand,prev,gate,depth⟩
    exact same.trans (ih (s:=a) (r:=y) (fun i j m => loc i j (List.mem_cons_of_mem _ m))
      (fun k m => outside k (List.mem_cons_of_mem _ m)))

theorem chart :
    let a := cascade q pool s r xs
    a.desk.shelf = s.desk.shelf ∧ a.desk.s.g.block = s.desk.s.g.block ∧
    a.desk.s.g.h = s.desk.s.g.h ∧ a.desk.s.owner = s.desk.s.owner := by
  induction xs generalizing s r with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons h t ih =>
    obtain ⟨x,y⟩ := h
    exact ih (s:=s.wake (pool (q.key x)) r x) (r:=y)

theorem Uniform.cascadeStep (h : s.Uniform) : (cascade q pool s r xs).Uniform := by
  induction xs generalizing s r with
  | nil => exact h
  | cons h0 t ih =>
    obtain ⟨x,y⟩ := h0
    exact ih (s:=s.wake (pool (q.key x)) r x) (r:=y) h.wake

theorem Covered.cascadeStep (h : s.Covered) : (cascade q pool s r xs).Covered := by
  induction xs generalizing s r with
  | nil => exact h
  | cons h0 t ih =>
    obtain ⟨x,y⟩ := h0
    exact ih (s:=s.wake (pool (q.key x)) r x) (r:=y) (coveredWake h)

theorem waiting (loc : s.Within q off xs) :
    ∀ k ∈ (cascade q pool s r xs).desk.waiting, k ∈ s.desk.waiting ∧
      ∀ u ∈ keys q.key xs, k ≠ off+u := by
  induction xs generalizing r s with
  | nil => exact fun _ m => ⟨m,by simp [keys]⟩
  | cons h t ih =>
    obtain ⟨x,y⟩ := h
    let a := s.wake (pool (q.key x)) r x
    intro k m
    obtain ⟨wait,abs⟩ := ih (s:=a) (r:=y)
      (fun i j mem => loc i j (List.mem_cons_of_mem _ mem)) k m
    obtain ⟨i,mi,idle,eq⟩ := Desk.waitingEq.mp wait
    have ne : s.desk.s.g.block i ≠ s.desk.s.g.block x :=
      fun same => (Desk.Discovery.inside (a:=s.desk) (p:=pool (q.key x)) (x:=r) same).2.2 idle
    have old := (Desk.Discovery.off (a:=s.desk) (p:=pool (q.key x)) (x:=r) ne).1.symm.trans idle
    refine ⟨Desk.waitingEq.mpr ⟨i,mi,old,eq⟩,?_⟩
    intro u mu
    rcases List.mem_cons.mp mu with f|mt
    · change u = q.key x at f
      subst u
      exact fun e => ne ((eq.trans e).trans (loc x y List.mem_cons_self).symm)
    exact abs _ mt

structure Booked (s : Log F P) (q : Tiles) (pool : Nat → Roster)
    (r level i j : Nat) : Prop where
  address : s.desk.s.g.block i = s.desk.s.g.block j
  input : s.desk.s.gate (s.desk.s.g.block i) = i
  parent : s.desk.s.prev (s.desk.s.g.block i) = some r
  rank : s.desk.s.depth (s.desk.s.g.block i) = level+1
  exit : s.desk.s.g.role j = .plus
  states : ∀ x, s.desk.s.g.block x = s.desk.s.g.block i →
    (s.desk.s.g.role x = .plus ↔ (pool (q.key i)).send i x) ∧
    (s.desk.s.candidate x = true ↔ (pool (q.key i)).site x) ∧
    s.desk.s.g.role x ≠ .idle

def Packed (s : Log F P) (q : Tiles) (pool : Nat → Roster) :
    Nat → Nat → Legs → Prop
  | _, _, [] => True
  | r, l, (i,j)::tail => s.Booked q pool r l i j ∧ s.Packed q pool j (l+1) tail

theorem Booked.cascadeStep (h : s.Booked q pool r level i j)
    (loc : s.Within q off xs)
    (outside : ∀ k ∈ keys q.key xs, s.desk.s.g.block i ≠ off+k) :
    (cascade q pool s j xs).Booked q pool r level i j := by
  have old (x : Nat) (same : s.desk.s.g.block x = s.desk.s.g.block i) :
      Fixed s (cascade q pool s j xs) x :=
    fixed loc (fun k m b => outside k m (same.symm.trans b))
  have e := old i rfl
  have p := old j h.address.symm
  refine ⟨e.block.trans (h.address.trans p.block.symm),e.gate.trans h.input,
    e.parent.trans h.parent,e.level.trans h.rank,p.role.trans h.exit,?_⟩
  intro x eq
  rw [(chart (s:=s) (xs:=xs) (q:=q) (pool:=pool) (r:=j)).2.1] at eq
  rw [(old _ eq).role,(old _ eq).named]
  exact h.states _ eq

#print axioms fixed
#print axioms chart
#print axioms waiting
#print axioms Booked.cascadeStep
end BoardCalendar.Log
