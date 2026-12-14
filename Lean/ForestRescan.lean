import ForestInstall
import ForestErasure

/-!
The first meeting is remembered by the *axes* of its two endpoints
and of the parent, not by a surviving edge.  Prove inductive closure
under subsequent leaf discoveries, then use actual masked insertion
plus arbitrary allowed grafts, or source insertion with no parent.
-/
namespace ForestChain
open Lean.Grind ParityCode ParityPrice ParityPriceRead ParityRoute ForestTransport
variable {V K X D P F : Type} {s : Forest V K D}
  {axis : V → X} {A : D → Prop} {n : Node X s.ls A}
  {drop : K → Prop} {p : Option V} {σ : D → Int}
  {U : X → Bool} {a b : X} {r : Option X}

namespace Edit
abbrev leaf (s : Forest V K D) (axis : V → X) (n : Node X s.ls A) (w : V)
    (dis : ∀ k, Apart (s.owns k) A) (sign : n.Normal σ) :
    Edit s axis n (fun _ => False) (some w) where
  retains := fun _ h => h.elim
  disjoint := fun k _ => dis k
  top := fun _ h => h.elim
  roots := by intro h; contradiction
  signs := fun _ _ _ _ hx hy => Node.signs sign hx hy
end Edit

structure Alarm (s : Forest V K D) (axis : V → X) (U : X → Bool)
    (a b : X) (r : Option X) : Prop where
  found : ∃ x y, axis x = a ∧ axis y = b ∧ s.unit x = s.unit y ∧
    (s.parent (s.unit x)).map axis = r ∧
    ∀ z, s.unit z = s.unit x → U (axis z) = true

namespace Alarm
theorem install (e : Edit s axis n drop p) (ha : n.live a) (hb : n.live b)
    (inside : ∀ x, n.live x → U x = true) :
    Alarm e.install (Edit.addr axis) U a b (p.map axis) := by
  refine ⟨.inr ⟨a,ha⟩,.inr ⟨b,hb⟩,rfl,rfl,rfl,?_,?_⟩
  · change (p.map e.lift).map (Edit.addr axis) = _
    rw [Option.map_map,show Edit.addr axis ∘ e.lift = axis from funext e.address]
  rintro (z|z) hz
  · contradiction
  exact inside _ z.property

theorem keep (q : Alarm s axis U a b r)
    (e : Edit s axis n (fun _ => False) p) :
    Alarm e.install (Edit.addr axis) U a b r := by
  obtain ⟨x,y,xa,yb,xy,par,mask⟩ := q.found
  refine ⟨.inl ⟨x,id⟩,.inl ⟨y,id⟩,xa,yb,?_,?_,?_⟩
  · exact congrArg some (Subtype.ext xy)
  · change ((s.parent (s.unit x)).map e.lift).map (Edit.addr axis) = _
    rw [Option.map_map,show Edit.addr axis ∘ e.lift = axis from funext e.address]
    exact par
  rintro (z|z) hz
  · exact mask z.val (congrArg Subtype.val (Option.some.inj hz))
  contradiction
#print axioms install
#print axioms keep

end Alarm

variable [IntModule P] [LE P] {sc : Scalars P} {h : X → Lex P} {offset : P}

structure Locked (s : Forest V K D) (axis : V → X) (U : X → Bool)
    (a b : X) (r : Option X) (sc : Scalars P) (h : X → Lex P) (offset : P) : Prop where
  step : s.Step sc (fun x => h (axis x)) offset
  seen : Alarm s axis U a b r
  tight : h a + h b = 0

namespace Locked
theorem install (e : Edit s axis n drop p)
    (old : s.Step sc (fun x => h (axis x)) offset)
    (fresh : n.Price sc h (Edit.base h axis offset p))
    (ha : n.live a) (hb : n.live b) (tight : h a + h b = 0)
    (inside : ∀ x, n.live x → U x = true) :
    Locked e.install (Edit.addr axis) U a b (p.map axis) sc h offset :=
  ⟨e.prices old fresh,Alarm.install e ha hb inside,tight⟩

variable (l : Locked s axis U a b r sc h offset)
include l

/-- One ordinary discovery. The entry can be either a bud, a negative
unit's chosen internal port, or a singleton gate. No restrictions on how
many times this theorem is applied. -/
theorem discover (n : Node X s.ls A) (w : V) (g : X)
    (dis : ∀ k, Apart (s.owns k) A) (sign : n.Normal σ)
    (localHeight : n.Price sc h (-h g)) (edge : h (axis w) + h g = 0) :
    Locked (Edit.leaf s axis n w dis sign).install (Edit.addr axis) U a b r sc h offset := by
  let e := Edit.leaf s axis n w dis sign
  refine ⟨e.prices l.step ?_,l.seen.keep e,l.tight⟩
  change n.Price sc h (h (axis w))
  rw [show h (axis w) = -h g by grind]
  exact localHeight

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

/-- This includes the case where the edge mentioned below has just been
created during the re-scan. -/
theorem noSecond {edge : X → X → Prop}
    (erased : ∀ w, r = some w → ∀ z, U z = true → ¬edge z w ∧ ¬edge w z)
    {x y : V} (xy : s.unit x ≠ s.unit y)
    (zero : h (axis x) + h (axis y) = 0) : ¬edge (axis x) (axis y) := by
  obtain ⟨u,v,ua,vb,uv,par,mask⟩ := l.seen.found
  apply s.afterMerge l.step (edge := fun i j => edge (axis i) (axis j)) uv _ xy
  · rw [ua,vb,zero,l.tight]
  intro w pw z hz
  rw [pw] at par
  exact erased (axis w) par.symm _ (mask z hz)

theorem source {x y : V} (none : r = Option.none) (xy : s.unit x ≠ s.unit y) :
    h (axis x) + h (axis y) ≠ 0 := by
  intro zero
  exact l.noSecond (edge := fun _ _ => True) (by rw [none]; simp) xy zero trivial

theorem distinct {x y : V} (eq : (h (axis x)).aux = (h (axis y)).aux) : x = y :=
  ForestSidon.injective s.model ((s.data l.step).singleAux (a := x) (b := y) eq)
#print axioms install
#print axioms discover
#print axioms noSecond
#print axioms source
#print axioms distinct

end Locked

open ForestErasure
variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  [Field F] [DecidableEq X] {M N : X → X → F} {w g t d : X} {side : X → Bool}

/-- Normal contraction, in row-parent coordinates. Transpose the
matrix for the other orientation. No erasure assumption on N. -/
theorem blocked (l : Locked s axis U a b (some w) sc h offset)
    (row : side w = true) (out : U w = false) (fresh : U d = false)
    (rt : w ≠ t) (pivot : M w g ≠ 0)
    (later : Grafts w U (merge M U w g t d) N)
    {x y : V} (xy : s.unit x ≠ s.unit y)
    (zero : h (axis x) + h (axis y) = 0) : ¬adjacent N side axis x y := by
  refine l.noSecond (edge := adjacent N side id) ?_ xy zero
  rintro _ h' z hz
  cases h'
  have clearZ := (stable later hz).trans (clear pivot out fresh rt hz)
  simp [adjacent,row,clearZ]
#print axioms blocked

end ForestChain
