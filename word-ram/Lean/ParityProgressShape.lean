import ParityTerminal
import ParityDefect
import ParityShieldTerm

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! An unrestricted intermediate real basis can split any number of input
pairs. Compare it with any paired selector using their symmetric difference.
No assumption on a nonsingular exchange minor or a matching is needed. -/
namespace ParityProgressShape
open Lean.Grind ParityLayout ParityBridge ParityTerminal ParityRank ParityBud
  ParityOptimal ParityShieldTerm ParityDefect
variable {V R K F P : Type} {G : Pairs V} {B N : List V} {f : V → Bool}
  {S : K → V → Bool} {q : K → P} {cs : List K} {a : V → P}
  {A : R → V → F} {rs : List R} {M L : V → V → F}

def one (f : V → Bool) (e : V × V) := f e.1 ^^ f e.2

def panel (G d : Pairs V) (f : V → Bool) := (ends G).filter f ++ ends d

def gap [IntModule P] (S : K → V → Bool) (cs : List K)
    (a : V → P) (q : K → P) (vs : List V) : P :=
  price a vs - floorCost S q cs vs

def xorReal [DecidableEq V] (B : List V) (use : V → Bool) (x : V) :=
  decide (x ∈ B) ^^ use x

theorem selected [DecidableEq V] (G : Pairs V) (use : V × V → Bool)
    (nd : (ends G).Nodup) :
    ∃ f : V → Bool, (ends G).filter f = ends (G.filter use) ∧
      ∀ e ∈ G, f e.1 = f e.2 := by
  induction G with
  | nil => exact ⟨fun _ => false,by simp [ends],by simp⟩
  | cons e g ih =>
    obtain ⟨x,y⟩ := e
    rw [ends] at nd
    obtain ⟨hx,h⟩ := List.nodup_cons.mp nd
    obtain ⟨hy,hd⟩ := List.nodup_cons.mp h
    obtain ⟨f,eq,cl⟩ := ih hd
    let v := fun z => if z = x ∨ z = y then use (x,y) else f z
    have tail (z) (hz : z ∈ ends g) : v z = f z := by
      have n : ¬(z = x ∨ z = y) := by
        rintro (rfl|rfl)
        · exact hx (List.mem_cons_of_mem _ hz)
        · exact hy hz
      exact if_neg n
    have eq' : (ends g).filter v = ends (g.filter use) :=
      (List.filter_congr tail).trans eq
    have vx : v x = use (x,y) := if_pos (Or.inl rfl)
    have vy : v y = use (x,y) := if_pos (Or.inr rfl)
    refine ⟨v,?_,?_⟩
    · cases h' : use (x,y) <;> simp [ends,vx,vy,h',eq']
    intro e he
    rcases List.mem_cons.mp he with rfl|he
    · exact vx.trans vy.symm
    have left : e.1 ∈ ends g := ParityTight.ends_iff.mpr ⟨e,he,.inl rfl⟩
    have right : e.2 ∈ ends g := ParityTight.ends_iff.mpr ⟨e,he,.inr rfl⟩
    rw [tail _ left,tail _ right,cl _ he]

theorem xor_single [DecidableEq V] (B : List V) (e : V × V)
    (closed : f e.1 = f e.2) : one (xorReal B f) e = single B e := by
  unfold one xorReal single
  rw [closed]
  cases f e.2 <;> cases decide (e.1 ∈ B) <;> cases decide (e.2 ∈ B) <;> rfl

variable [Field F] [DecidableEq V]

theorem exchange (d : Pairs V) (part : (ends G).Perm (B++N))
    (nd : (B++N++ends d).Nodup)
    (old : Basis A rs B) (alt : Basis A rs ((ends G).filter f))
    (z : Represents A rs B N (dr d) (dc d) M L) :
    ∃ xs ys, (xs++ys).Perm (panel G d (xorReal B f)) ∧ minor M xs ys ≠ 0 := by
  let H := B.filter f
  let X := B.filter (fun i => !f i)
  let Y := N.filter f
  have split : B.Perm (H++X) := filter_split B f
  have sy : Y.Sublist N := List.filter_sublist
  have sx : X.Sublist B := List.filter_sublist
  have p := part.filter f
  rw [List.filter_append] at p
  have other : Basis A rs (H++Y) := basis_perm A _ alt p
  have free := exchange_free z H X Y split sy.subset other
  have order : ((X++dr d)++(Y++dc d)).Perm ((X++Y)++ends d) :=
    (grouping _ _ _ _).trans ((split_dummy d).append_left _)
  have nd' := List.nodup_append.mp
    (order.nodup_iff.mpr (nd.sublist ((sx.append sy).append (.refl _))))
  have det := free_minor _ _ _ nd'.1 nd'.2.1 (by
    have l := old.1
    have l' := other.1
    have e := split.length_eq
    simp only [dr,dc,List.length_map,List.length_append] at l' e ⊢
    omega) free
  refine ⟨_,_,order.trans ?_,det⟩
  have p' := part.filter (xorReal B f)
  rw [List.filter_append] at p'
  have l : B.filter (xorReal B f) = X := by
    apply List.filter_congr
    intro i hi
    simp [xorReal,hi]
  have r : N.filter (xorReal B f) = Y := by
    apply List.filter_congr
    intro i hi
    have no := no_overlap (List.nodup_append.mp nd).1 hi
    simp [xorReal,no]
  rw [l,r] at p'
  exact p'.symm.append_right _

variable [IntModule P] [LE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P]
  [OrderedAdd P]

omit [DecidableEq V] in
theorem bound {xs ys vs : List V} (order : (xs++ys).Perm vs)
    (det : minor M xs ys ≠ 0)
    (nn : ∀ k ∈ cs, 0 ≤ q k)
    (df : ∀ i j, M i j ≠ 0 → sep S q cs i j ≤ a i + a j) :
    0 ≤ gap S cs a q vs := by
  obtain ⟨es,p,nz⟩ := minor_matching M xs ys det
  have cov := p.trans order
  have lo := (lower (S:=S) nn cov).1
  have hi := cost_dual (m:=es) (Q:=sep S q cs) (a:=a) (fun e he => df _ _ (nz _ he))
  rw [price_perm a cov] at hi
  unfold gap
  grind

#print axioms selected
#print axioms xor_single
#print axioms exchange
#print axioms bound
end ParityProgressShape
