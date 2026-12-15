import PortChartRing

namespace PortChart.Street
open Lean.Grind ForestChain PortChartRebase ParityRoute
variable {ls : List Nat} {A : Nat→Prop} {σ τ f g p q : Nat→Int}
  {c : Wheel} {i j k m n l : Nat} {b d e : Bool}


namespace Wheel

/-- Two source-to-collision arms. Starting block, when present, is on
lane true at lower depth than either arm. Its two endpoint words are
lo, hi. All other slots carry a single word lo and hi=0. We only need
the weaker algebraic hypotheses below, not the zero-hi requirement. -/
structure Tracks where
  use : Nat → Prop
  own : Nat → Nat
  lane : Nat → Bool
  depth : Nat → Nat
  lo : Nat → Int
  hi : Nat → Int

def Tracks.turn (v : Tracks) (i j : Nat) : Bool :=
  decide (v.lane i=v.lane j ∧ v.depth j<v.depth i)

def Tracks.pick (v : Tracks) (i : Nat) (b : Bool) (j : Nat) : Bool :=
  if v.turn i j then b else !b

def Tracks.frame (v : Tracks) : Wheel where
  use := v.use
  own := v.own
  total := fun l=>v.lo l+v.hi l
  side := fun i b l=>if v.own l=i then 0 else
    if v.pick i b (v.own l) then v.lo l else v.hi l

structure Tracks.Law (v : Tracks) (ls : List Nat) (σ : Nat→Int) (A : Nat→Prop) : Prop where
  active : ∀ l,A l → v.use (v.own l)
  scope : ∀ l,A l → l∈ls
  sep : ∀ i,v.use i → ∀j,v.use j → v.lane i=v.lane j → v.depth i=v.depth j → i=j
  left : Thin ls σ A v.lo
  right : Thin ls σ A v.hi
  odd : ∀ i,v.use i → ∃l,A l ∧ v.own l=i ∧ v.lo l+v.hi l=σ l ∧ σ l≠0

variable {v : Tracks}

theorem Tracks.pick_flip (v : Tracks) (i j : Nat) (b : Bool) :
    v.pick i (!b) j = !(v.pick i b j) := by
  simp only [Tracks.pick]
  split <;> simp

theorem Tracks.look (x : v.own l=k) (ne : i≠k) :
    v.frame.side i b l = if v.pick i b k then v.lo l else v.hi l := by
  simp [Tracks.frame,x,Ne.symm ne]

theorem Tracks.together (a : i≠k) (s : j≠k) (eq : v.pick i b k=v.pick j d k) :
    v.frame.Agree A k (v.frame.side i b) (v.frame.side j d) := by
  intro l x
  rw [Tracks.look x.2 a,Tracks.look x.2 s,eq]

theorem Tracks.Law.compare (h : v.Law ls σ A) (a : v.use i) (s : v.use j)
    (ne : i≠j) : (v.turn i j=v.turn j i ↔ v.lane i≠v.lane j) := by
  have t := h.sep _ a _ s
  simp only [Tracks.turn]
  grind

theorem Tracks.Law.reflect (h : v.Law ls σ A) (u : v.use k) (a : i≠k) (s : j≠k)
    (agree : v.frame.Agree A k (v.frame.side i b) (v.frame.side j d)) :
    v.pick i b k=v.pick j d k := by
  obtain ⟨l,m,z,p,n⟩ := h.odd k u
  have eq := agree _ ⟨m,z⟩
  rw [Tracks.look z a, Tracks.look z s] at eq
  have ne : v.lo l≠v.hi l := by
    by_cases zero : v.lo l=0
    · omega
    have := (h.left _ zero).2.2
    omega
  grind

theorem Tracks.Law.triangle (h : v.Law ls σ A) (u : v.use i) (w : v.use j) (y : v.use k)
    (a : i≠j) (s : i≠k) (m : j≠k)
    (agree : v.frame.Agree A k (v.frame.side i b) (v.frame.side j d)) (e : Bool) :
    v.frame.Agree A j (v.frame.side i b) (v.frame.side k e) ∨
    v.frame.Agree A i (v.frame.side j d) (v.frame.side k e) := by
  have q := h.reflect y s m agree
  have p := h.compare u w a
  have r := h.compare u y s
  have t := h.compare w y m
  suffices v.pick i b j=v.pick k e j ∨ v.pick j d i=v.pick k e i from
    this.imp (Tracks.together a m.symm) (Tracks.together a.symm s.symm)
  have s₁ := Bool.eq_false_or_eq_true (v.lane i)
  have s₂ := Bool.eq_false_or_eq_true b
  unfold Tracks.pick at *
  grind (splits := 16)

theorem Tracks.Law.polar (h : v.Law ls σ A) : v.frame.Polar ls σ A := by
  refine ⟨h.active,h.scope,?_,?_,?_,?_,?_,?_,
    fun _ _ _ a u y s m n b d e eq=>h.triangle a u y s m n eq e⟩
  · intro i _ b l nz
    simp only [Tracks.frame] at nz ⊢
    split at nz
    · contradiction
    rename_i e
    rw [ite_eq_right e]
    split
    next z => exact h.left _ (by simpa [z] using nz)
    next z => exact h.right _ (by simpa [z] using nz)
  · intro i _ b l x
    simp [Tracks.frame,show v.own l=i from x.2]
  · intro i _ b l ne
    change v.own l≠i at ne
    simp only [Tracks.frame,ite_eq_right ne,Tracks.pick_flip]
    cases v.pick i b (v.own l) <;> simp [Int.add_comm]
  · intro l n
    have z : v.lo l=0 := Classical.byContradiction (fun t=>n (h.left _ t).1)
    have y : v.hi l=0 := Classical.byContradiction (fun t=>n (h.right _ t).1)
    simp [Tracks.frame,z,y]
  · intro i a
    obtain ⟨l,m,x,y,z⟩ := h.odd i a
    exact ⟨l,⟨m,x⟩,y,z⟩
  intro i j k _ _ _ a s b d
  by_cases eq : v.pick i b k=v.pick j d k
  · exact .inl (Tracks.together a s eq)
  apply Or.inr
  apply Tracks.together a s
  rw [Tracks.pick_flip]
  cases f : v.pick i b k <;> cases g : v.pick j d k <;> grind

theorem Tracks.Law.chart (h : v.Law ls σ A) (bound : small σ) (use : v.use i)
    (zero : ∀l,v.frame.side i true l=0) : v.frame.Chart ls σ A := by
  refine ⟨h.polar,⟨i,true,use,zero,by simp⟩,?_,bound⟩
  intro l
  change v.lo l+v.hi l=0 ∨ v.lo l+v.hi l=σ l ∨ v.lo l+v.hi l=σ l+σ l
  have a : v.lo l=0 ∨ v.lo l=σ l := by
    by_cases z : v.lo l=0
    · exact Or.inl z
    exact Or.inr (h.left _ z).2.2
  have y : v.hi l=0 ∨ v.hi l=σ l := by
    by_cases z : v.hi l=0
    · exact Or.inl z
    exact Or.inr (h.right _ z).2.2
  omega

#print axioms Tracks.pick_flip
#print axioms Tracks.look
#print axioms Tracks.together
#print axioms Tracks.Law.compare
#print axioms Tracks.Law.reflect
#print axioms Tracks.Law.triangle
#print axioms Tracks.Law.polar
#print axioms Tracks.Law.chart
end Wheel
end PortChart.Street
