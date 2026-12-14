import ParityForest

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Passing local outlet certificates to the sender forest.
Each active block has one direction. An unmarked common root may
instead have its own chart origin and at most one sending point.
-/
namespace ParityUnits
open ParityRoute ParityNest ParityGuard ParityForest
variable {V K L P : Type} {g : Frame V K P} {ls : List L}
  {owner : L → K} {k : K}

structure Piece (V : Type) (ls : List L) where
  h : V → Int
  area : L → Prop
  stem : V
  ports : V → Prop
  proof : Outlet ls h area stem ports
  forward : Bool
  gate : V

variable (p : Piece V ls)
def enter := if p.forward then p.stem else p.gate
def exitAt (x : V) := if p.forward then x else p.gate
def Sends (x : V) := if p.forward then p.ports x else x = p.stem ∧ p.ports p.gate
def digits (x : V) := p.proof.dig (exitAt p x)

theorem port_ok (x : V) (hx : Sends p x) : p.ports (exitAt p x) := by
  unfold Sends at hx
  unfold exitAt
  split <;> split at hx <;> first | contradiction | exact hx | exact hx.2

theorem point (x y : V) (hx : Sends p x) (hy : Sends p y)
    (e : ∀ i ∈ ls, digits p x i = digits p y i) : x = y := by
  have h := p.proof.unique _ _ (port_ok p x hx) (port_ok p y hy) e
  cases hf : p.forward
  · simp [Sends,hf] at hx hy
    exact hx.1.trans hy.1.symm
  · simpa [exitAt,hf] using h

theorem price (x : V) (hx : Sends p x) (t : Int) (ht : p.h (enter p) + t = 0) :
    p.h x = code (digits p x) ls + t := by
  unfold digits
  rw [←p.proof.sum _ (port_ok p x hx)]
  cases hf : p.forward <;> simp [Sends,enter,exitAt,hf] at hx ht ⊢
  · rw [hx.1]; omega
  · omega

def base (g : Frame V K P) (value : P → Int) (v : Option V) : Int :=
  match v with
  | none => 0
  | some x => value (g.h x)

structure Units (g : Frame V K P) (L : Type) where
  ls : List L
  owner : L → K
  depth : K → Nat
  value : P → Int
  prev : K → Option V
  unit : K → Option (Piece V ls)
  privateLine : ∀ k p, unit k = some p → ∀ i ∈ ls, p.area i → owner i = k
  origin : V
  parent : ∀ x y, g.role x = .plus → prev (g.block x) = some y →
      g.role y = .plus ∧ depth (g.block y) < depth (g.block x)
  ready : ∀ x, g.role x = .plus →
    match unit (g.block x) with
    | none => x = origin ∧ depth (g.block x) = 0 ∧
        (∀ k, depth k = 0 → k = g.block x) ∧ value (g.h x) = 0 ∧ prev (g.block x) = none
    | some p => Sends p x ∧ value (g.h x) = p.h x ∧
        p.h (enter p) + base g value (prev (g.block x)) = 0

variable (u : Units g L)
def step (x : V) : L → Int :=
  match u.unit (g.block x) with
  | none => fun _ => 0
  | some t => digits t x

def forest : Forest g L where
  ls := u.ls
  owner := u.owner
  depth := u.depth
  value := u.value
  prev := u.prev
  step := step u
  parent := u.parent
  size := by
    intro x hx
    have h := u.ready x hx
    unfold step
    cases t : u.unit (g.block x) <;> rw [t] at h
    · intro i; simp
    · rename_i v; exact v.proof.size _ (port_ok _ _ h.1)
  localLine := by
    intro x hx i hi hn
    have h := u.ready x hx
    unfold step at hn
    cases t : u.unit (g.block x) with
    | none => simp [t] at hn
    | some v =>
      rw [t] at h hn
      exact u.privateLine _ _ t i hi (v.proof.support _ (port_ok _ _ h.1) i hi hn)
  marked := by
    intro x hx
    have h := u.ready x hx
    unfold step
    cases t : u.unit (g.block x) with
    | none =>
      rw [t] at h
      exact .inr ⟨h.2.1,h.2.2.1⟩
    | some v =>
      rw [t] at h
      exact .inl (v.proof.nonzero _ (port_ok _ _ h.1))
  distinct := by
    intro x y hx hy eq de
    have l := u.ready x hx
    have r := u.ready y hy
    unfold step at de
    rw [←eq] at r de
    cases t : u.unit (g.block x) <;> rw [t] at l r de
    · exact l.1.trans r.1.symm
    · exact point _ _ _ l.1 r.1 de
  price := by
    intro x hx
    have h := u.ready x hx
    change _ = code (step u x) u.ls + base g u.value (u.prev (g.block x))
    unfold step
    cases t : u.unit (g.block x) with
    | none =>
      rw [t] at h
      rw [h.2.2.2.1,h.2.2.2.2,ParityChain.code_zero _ _ (by intro i _; rfl)]
      rfl
    | some v =>
      rw [t] at h
      exact h.2.1.trans (price v x h.1 _ h.2.2)

include u in
theorem unique_senders [DecidableEq K] : Unique g := ParityForest.unique (forest u)

#print axioms port_ok
#print axioms point
#print axioms price
#print axioms unique_senders
end ParityUnits
