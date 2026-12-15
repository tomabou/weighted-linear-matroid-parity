import ForestRescan

/-!
A variation for the older executable singleton search. That search
preserves the forest across dual steps; its first meeting may have a
whole empty arm, not necessarily the immediate-singleton case. Here
the exterior sender remains in its own unit and the other endpoint is
retained by the new unit. No BR4 or future parent-edge claim is made.
-/
namespace ForestChain
open Lean.Grind ParityCode ParityPrice ParityRoute ForestTransport
variable {V K X D P F : Type} {s : Forest V K D}
  {axis : V → X} {A : D → Prop} {n : Node X s.ls A}
  {drop : K → Prop} {p : Option V} {σ : D → Int}
  {U : X → Bool} {a b : X} {r : Option X}
  [IntModule P] [LE P] {sc : Scalars P} {h : X → Lex P} {offset : P}

def Ends (n : Node X s.ls A) (r : Option X) (a b : X) :=
  (n.live a ∧ n.live b) ∨ (n.live a ∧ r = some b) ∨ (n.live b ∧ r = some a)

def SplitPair (s : Forest V K D) (axis : V → X) (U : X → Bool) (a b : X) (r : Option X) :=
  ∃ i j, axis i = a ∧ axis j = b ∧ s.unit i ≠ s.unit j ∧
    ((U a = true ∧ r = some b) ∨ (U b = true ∧ r = some a))

structure Watch (s : Forest V K D) (axis : V → X) (U : X → Bool)
    (a b : X) (r : Option X) (sc : Scalars P) (h : X → Lex P) (offset : P) : Prop where
  step : s.Step sc (fun x => h (axis x)) offset
  hit : Alarm s axis U a b r ∨ SplitPair s axis U a b r
  tight : h a + h b = 0

namespace Watch
theorem start (e : Edit s axis n drop p)
    (old : s.Step sc (fun x => h (axis x)) offset)
    (fresh : n.Price sc h (Edit.base h axis offset p))
    (ends : Ends (s:=s) n (p.map axis) a b) (tight : h a + h b = 0)
    (inside : ∀ x, n.live x → U x = true) :
    Watch e.install (Edit.addr axis) U a b (p.map axis) sc h offset := by
  refine ⟨e.prices old fresh,?_,tight⟩
  have keeps (v : V) (hv : p = some v) : ¬drop (s.unit v) := by
    intro rem
    have h := e.top _ rem
    rw [hv,level] at h
    omega
  rcases ends with ⟨ha,hb⟩|⟨ha,hb⟩|⟨hb,ha⟩
  · exact .inl (Alarm.install e ha hb inside)
  · obtain ⟨v,hv,y⟩ := Option.map_eq_some_iff.mp hb
    exact .inr ⟨.inr ⟨a,ha⟩,.inl ⟨v,keeps v hv⟩,rfl,y,by intro z; contradiction,
      .inl ⟨inside a ha,hb⟩⟩
  obtain ⟨v,hv,y⟩ := Option.map_eq_some_iff.mp ha
  exact .inr ⟨.inl ⟨v,keeps v hv⟩,.inr ⟨b,hb⟩,y,rfl,by intro z; contradiction,
    .inr ⟨inside b hb,ha⟩⟩

variable (l : Watch s axis U a b r sc h offset)
include l

theorem discover (n : Node X s.ls A) (w : V) (g : X)
    (dis : ∀ k, Apart (s.owns k) A) (sign : n.Normal σ)
    (localHeight : n.Price sc h (-h g)) (edge : h (axis w) + h g = 0) :
    Watch (Edit.leaf s axis n w dis sign).install (Edit.addr axis) U a b r sc h offset := by
  let e := Edit.leaf s axis n w dis sign
  refine ⟨e.prices l.step ?_,?_,l.tight⟩
  · change n.Price sc h (h (axis w))
    rw [show h (axis w) = -h g by grind]
    exact localHeight
  rcases l.hit with q|⟨x,y,hx,hy,ne,sides⟩
  · exact .inl (q.keep e)
  exact .inr ⟨.inl ⟨x,id⟩,.inl ⟨y,id⟩,hx,hy,
    fun he => ne (congrArg Subtype.val (Option.some.inj he)),sides⟩

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem noSecond {edge : X → X → Prop}
    (erased : ∀ w, r = some w → ∀ z, U z = true → ¬edge z w ∧ ¬edge w z)
    {x y : V} (xy : s.unit x ≠ s.unit y)
    (zero : h (axis x) + h (axis y) = 0) : ¬edge (axis x) (axis y) := by
  rcases l.hit with q|⟨u,v,ua,vb,uv,sides⟩
  · exact Locked.noSecond ⟨l.step,q,l.tight⟩ erased xy zero
  apply ForestAfter.immediate s.model (s.data l.step)
      (edge := fun i j => edge (axis i) (axis j)) uv _ xy
  · rw [ua,vb,zero,l.tight]
  rw [ua,vb]
  rcases sides with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact erased _ h₂ _ h₁
  exact (erased _ h₂ _ h₁).symm

theorem distinct {x y : V} (eq : (h (axis x)).aux = (h (axis y)).aux) : x = y :=
  ForestSidon.injective s.model ((s.data l.step).singleAux (a := x) (b := y) eq)

theorem source {x y : V} (none : r = Option.none) (xy : s.unit x ≠ s.unit y) :
    h (axis x) + h (axis y) ≠ 0 := by
  intro zero
  exact l.noSecond (edge := fun _ _ => True) (by rw [none]; simp) xy zero trivial

open ForestErasure
variable [Field F] [DecidableEq X] {M N : X → X → F} {w g t d : X} {side : X → Bool}
theorem blocked (par : r = some w)
    (row : side w = true) (out : U w = false) (fresh : U d = false)
    (rt : w ≠ t) (pivot : M w g ≠ 0)
    (later : Grafts w U (merge M U w g t d) N)
    {x y : V} (xy : s.unit x ≠ s.unit y)
    (zero : h (axis x) + h (axis y) = 0) : ¬adjacent N side axis x y := by
  refine l.noSecond (edge := adjacent N side id) ?_ xy zero
  intro z h' v hv
  rw [par] at h'
  cases h'
  have clearZ := (stable later hv).trans (clear pivot out fresh rt hv)
  simp [adjacent,row,clearZ]
#print axioms start
#print axioms discover
#print axioms noSecond
#print axioms distinct
#print axioms source
#print axioms blocked

end Watch
end ForestChain
