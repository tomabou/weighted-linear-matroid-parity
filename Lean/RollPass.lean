import RollGauge
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! A counted pass at runtime height, including both stride updates. -/
namespace RollPass
open Lean.Grind RollCode RollSwap RollGauge ParityMachine

def body (rev : Bool) (a b : Nat) :=
  (if rev then cmd true a b ;;ₛ change true a b
   else change false a b ;;ₛ cmd false a b) ;;ₛ .atom (.dec 10)

def price (a b N : Nat) := changeCost a b N + cost a b N + 1

variable {F : Type} [Field F] [DecidableEq F]
  {x y z u : Tape F} {a b h w N k : Nat}

structure Level (x : Tape F) (a b N h k : Nat) : Prop extends Vector x N where
  baseB : x.ix 8=b^h
  baseAB : x.ix 9=(a*b)^h
  count : x.ix 10=k
  goal : x.ix 11=0

structure Saved (x y : Tape F) : Prop where
  monotone : x.ix 0 ≤ y.ix 0
  alloc : x.ix 2 ≤ y.ix 2
  high : ∀ i, 15≤i → y.ix i=x.ix i
  stable : ∀ i, 2≤i → i<x.ix 2 → y.mem i=x.mem i

omit [Field F] [DecidableEq F] in
theorem Saved.trans (s : Saved x y) (t : Saved y z) : Saved x z :=
  ⟨Nat.le_trans s.monotone t.monotone,Nat.le_trans s.alloc t.alloc,
   fun i hi => (t.high i hi).trans (s.high i hi),
   fun i lo lt => (t.stable i lo (Nat.lt_of_lt_of_le lt s.alloc)).trans (s.stable i lo lt)⟩

omit [Field F] [DecidableEq F] in
theorem safe (s : Keep x y) : Saved x y :=
  ⟨Nat.le_of_eq (s.index 0 (by decide)).symm, Nat.le_of_eq (s.index 2 (by decide)).symm,
    fun i hi => s.index i (by omega),fun _ _ _ => by rw [s.mem]⟩

omit [DecidableEq F] in
theorem protectedData (v : Vector x N) (p : Frame x y N) : Saved x y := by
  have := v.dim
  have := v.space
  have := p.dim
  have := p.space
  have := p.alloc
  exact ⟨by omega,by omega,fun i hi => p.high i (by omega),p.stable⟩

omit [DecidableEq F] in
theorem decrement (x : Tape F) : Saved x (act x (.dec 10)) := by
  refine ⟨Nat.le_refl _,Nat.le_refl _,?_,fun _ _ _ => rfl⟩
  intro i hi
  simp only [act,setI,put,show i≠10 by omega,if_false]

omit [DecidableEq F] in
theorem endLevel (v : Vector y N) (p : y.ix 8=b^h) (q : y.ix 9=(a*b)^h)
    (count : y.ix 10=k+1) (goal : y.ix 11=0) :
    Level (act y (.dec 10)) a b N h k :=
  ⟨⟨v.zero,v.low,v.dim,v.space⟩,p,q,by simp [act,setI,put,count],goal⟩

def Move (x y : Tape F) (a b h w h' w' : Nat) := ∀ i j,
    y.mem (y.ix 0+RollOrder.pack a b h' w' i j) =
      x.mem (x.ix 0+RollOrder.pack a b h w i j)

theorem down (pa : 0<a) (pb : 0<b)
    (s : Level x a b ((a*b)^(h+1+w)) (h+1) (k+1)) :
    ∃ y, Runs (body false a b) x y (price a b ((a*b)^(h+1+w))) ∧
      Saved x y ∧ Level y a b ((a*b)^(h+1+w)) h k ∧ Move x y a b (h+1) w h (w+1) := by
  have le : (a*b)^h ≤ (a*b)^(h+1+w) := Nat.pow_le_pow_right (Nat.mul_pos pa pb) (by omega)
  obtain ⟨z,e,g,p,q⟩ := update (rev:=false) pa pb s.baseB s.baseAB le
  obtain ⟨u,f,r,m⟩ := RollSwap.forward pa pb (g.vector s.toVector) p q
  have lev := endLevel r.toVector ((r.high 8 (by decide)).trans p)
    ((r.high 9 (by decide)).trans q)
    ((r.high 10 (by decide)).trans ((g.index 10 (by decide)).trans s.count))
    ((r.high 11 (by decide)).trans ((g.index 11 (by decide)).trans s.goal))
  refine ⟨_,(e.seq f).seq (Runs.atom _ (.dec 10)),
    ((safe g).trans (protectedData (g.vector s.toVector) r)).trans (decrement u),lev,?_⟩
  intro i j
  have eq := m i j
  rw [g.mem,g.index 0 (by decide)] at eq
  exact eq

theorem up (pa : 0<a) (pb : 0<b)
    (s : Level x a b ((a*b)^(h+1+w)) h (k+1)) :
    ∃ y, Runs (body true a b) x y (price a b ((a*b)^(h+1+w))) ∧
      Saved x y ∧ Level y a b ((a*b)^(h+1+w)) (h+1) k ∧ Move x y a b h (w+1) (h+1) w := by
  have le : (a*b)^h ≤ (a*b)^(h+1+w) := Nat.pow_le_pow_right (Nat.mul_pos pa pb) (by omega)
  obtain ⟨z,e,r,m⟩ := RollSwap.backward pa pb s.toVector s.baseB s.baseAB
  obtain ⟨u,f,g,p,q⟩ := update (rev:=true) pa pb ((r.high 8 (by decide)).trans s.baseB)
    ((r.high 9 (by decide)).trans s.baseAB) le
  have lev := endLevel (g.vector r.toVector) p q
    ((g.index 10 (by decide)).trans ((r.high 10 (by decide)).trans s.count))
    ((g.index 11 (by decide)).trans ((r.high 11 (by decide)).trans s.goal))
  rw [price,Nat.add_comm (changeCost _ _ _)]
  refine ⟨_,(e.seq f).seq (Runs.atom _ (.dec 10)),
    ((protectedData s.toVector r).trans (safe g)).trans (decrement u),lev,?_⟩
  intro i j
  change u.mem (u.ix 0+_)=_
  rw [g.mem,g.index 0 (by decide)]
  exact m i j

#print axioms down
#print axioms up
end RollPass
