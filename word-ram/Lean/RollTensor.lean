import RollBlocks
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Multiplication by a fixed bilinear table, via the three mode
transforms and the intervening entrywise product, in any characteristic.
There is no separately assumed Kronecker power identity. -/
namespace RollTensor
open Lean.Grind TensorTape TensorForms TensorBlocks RollScalar RollPower RollModes
  RollBlocks ParityBridge
attribute [local instance] Semiring.natCast Ring.intCast

abbrev Pair (F : Type) := Bool → Nat → F
variable {F : Type} [Field F] [DecidableEq F] (t : Table)

def Packed (h : Nat) (v : Pair F) (p : Data F) :=
  ∀ x ∈ inputs t h, v x.1 (atInput t h x) = p x

def lift (h : Nat) (v : Pair F) (s : Bool) :=
  modes (area t) t.r (beforeMap t s) h 1 (v s)

def active (h : Nat) (v : Pair F) (j : Nat) := lift t h v false j * lift t h v true j

def image (h : Nat) (v : Pair F) :=
  modes t.r (square t) (afterMap t) h 1 (active t h v)

def down (h : Nat) (v : Pair F) (k : Nat) (s : Bool) :=
  RollModes.select (area t) h (beforeMap t s) (v s) k

omit [Field F] [DecidableEq F] in
theorem fill {h : Nat} {v : Pair F} {p : Data F} (packed : Packed t (h+1) v p)
    {x : Slot} (hx : x ∈ inputs t h) {i : Cell} (hi : i ∈ block t x.1) :
    v x.1 (digit (cols t x.1) i*(area t)^h + atInput t h x) = p (combine t x i) := by
  obtain ⟨s,z⟩ := x
  rw [←chunk t h z hi]
  exact packed _ (combine_mem t hx hi)

omit [DecidableEq F] in
theorem reduced {h : Nat} {v : Pair F} {p : Data F}
    (packed : Packed t (h+1) v p) (k : Nat) :
    Packed t h (down t h v k) (pre t k p) := by
  intro x hx
  unfold down RollModes.select beforeMap pre
  apply congr_lin
  intro i hi
  exact congrArg (fun z => value t.L (t.src x.1 k i)*z) (fill t packed hx hi)

theorem branch (ok : Valid t F) (h : Nat) (v : Pair F) {k i : Nat}
    (hk : k<t.r) (hi : i<t.r^h) :
    active t (h+1) v (k*t.r^h+i) = active t h (down t h v k) i := by
  have pos : 0 < t.r := by omega
  unfold active lift
  rw [leading (RollBlocks.before_ok t ok false) pos _ hk hi,
    leading (RollBlocks.before_ok t ok true) pos _ hk hi]
  rfl

theorem after_row (ok : Valid t F) (h : Nat) (v : Pair F) (z : Cell)
    (i : Nat) (hi : i<t.r^h) :
    RollModes.select t.r h (afterMap t) (active t (h+1) v) (digit t.d (head t z)) i =
      lin (List.range t.r) (fun k =>
        value t.L (t.dst (head t z) k) * active t h (down t h v k) i) := by
  have valid := (grid_mem.mp (head_mem t z)).2
  unfold RollModes.select afterMap
  rw [undigit valid]
  apply congr_lin
  intro k hk
  exact congrArg (fun y => value t.L (t.dst (head t z) k)*y)
    (branch t ok h v (List.mem_range.mp hk) hi)

theorem same {a b h : Nat} {f : (Nat → F) → Nat → F} {c : Map}
    (law : Law a b c f) (pb : 0<b) {v w : Nat → F}
    (e : ∀ i, i<a^h → v i=w i) {j : Nat} (hj : j<b^h) :
    modes a b f h 1 v j = modes a b f h 1 w j := by
  simpa only [Nat.zero_mul,Nat.zero_add] using
    separate (u:=1) (t:=0) (v:=v) (w:=w) law pb h
      (fun i hi => by simpa using e i hi) (by decide) hj

theorem combine_image (ok : Valid t F) (h : Nat) (v : Pair F) (z : Cell) :
    image t (h+1) v (atOutput t (h+1) z) =
      post t (fun p => image t h (down t h v p.1) (atOutput t h p.2)) z := by
  have valid := grid_mem.mp (head_mem t z)
  have hd : digit t.d (head t z) < square t := RollLayer.address valid.1 valid.2
  have target := outputBound t h (tail t z)
  unfold image post
  rw [unchunk,leading (RollBlocks.after_ok t ok) (squarePos t) _ hd target]
  rw [same (RollBlocks.after_ok t ok) (squarePos t) (after_row t ok h v z) target]
  exact combinations (a:=t.r) (b:=square t) (postLinear t (F:=F))
    (List.range t.r) (fun k => value t.L (t.dst (head t z) k))
    (fun k => active t h (down t h v k)) h 1 _

theorem product_ok (ok : Valid t F) (h : Nat) {v : Pair F} {p : Data F}
    (packed : Packed t h v p) {z : Cell} (hz : z ∈ outputs t h) :
    image t h v (atOutput t h z) = product (t.b^h) p z := by
  induction h generalizing z p v with
  | zero =>
    have left := packed (false,0,0) (by simp [input_mem])
    have right := packed (true,0,0) (by simp [input_mem])
    have pos := grid_mem.mp hz
    rw [Nat.pow_zero] at pos
    have ez : z=(0,0) := Prod.ext (by change z.1 = 0;omega) (by change z.2 = 0;omega)
    subst z
    change v false 0 = p (false,0,0) at left
    change v true 0 = p (true,0,0) at right
    simp [image,active,lift,modes,atOutput,addr,product,lin,left,right,Semiring.add_zero]
  | succ h ih =>
    rw [combine_image t ok,←tensor t ok p h z]
    unfold post
    apply congr_lin
    intro k _
    exact congrArg (fun x => value t.L (t.dst (head t z) k) * x)
      (ih (reduced t packed k) (tail_mem t hz))

#print axioms reduced
#print axioms branch
#print axioms combine_image
#print axioms product_ok
end RollTensor
