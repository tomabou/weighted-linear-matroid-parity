import ParityBRSweepArms

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Point sums in a single sender chart. Shared ancestors need no
special treatment. Look only at the private digits of a deepest endpoint. -/
namespace ParityBRDeepest
open ParityBRSweep ParityForest ParityGuard ParityRoute
variable {V D R Q : Type} {g : Frame V D Q} {i j x y : V}
  {G : ParityBR.Graph V} {f : ParityPD.Frame V} {X Y : List V}
  [DecidableEq D] (F : Forest g R)

theorem off (hi : g.role i = .plus) (d : F.depth (g.block i) ≤ F.depth (g.block x))
    (ne : g.block x ≠ g.block i) (l : R) (hl : l ∈ F.ls) (own : F.owner l = g.block x) :
    (paths F).coeff i l = 0 := by
  apply Classical.byContradiction
  intro hn
  have lt : F.depth (F.owner l) < F.depth (g.block i) :=
    (paths F).ancestors _ hi l hl hn (by change F.owner l ≠ g.block i; rwa [own])
  rw [own] at lt
  omega

theorem top (hx : g.role x = .plus) (hi : g.role i = .plus)
    (di : F.depth (g.block i) ≤ F.depth (g.block x))
    (eq : ∀ l ∈ F.ls, F.owner l = g.block x → (paths F).coeff x l = (paths F).coeff i l) :
    x = i := by
  apply (paths F).outlet x i hx hi _ eq
  by_cases ne : g.block x = g.block i
  · exact ne
  rcases (paths F).endpoint x hx with ⟨l,hl,ho,nz⟩|⟨z,one⟩
  · exact False.elim (nz ((eq _ hl ho).trans (off F hi di ne l hl ho)))
  · change F.depth (g.block x) = 0 at z
    exact (one (g.block i) (show F.depth (g.block i) = 0 by omega)).symm

theorem arm (hi : g.role i = .plus) (hx : g.role x = .plus)
    (hj : g.role j = .plus) (hy : g.role y = .plus)
    (sep : g.block i ≠ g.block j ∧ g.block i ≠ g.block y ∧
      g.block x ≠ g.block j ∧ g.block x ≠ g.block y)
    (deep : max (F.depth (g.block j)) (F.depth (g.block y)) ≤
      max (F.depth (g.block i)) (F.depth (g.block x)))
    (d : ∀ l ∈ F.ls, (paths F).coeff i l - (paths F).coeff x l =
      (paths F).coeff y l - (paths F).coeff j l) : i = x ∧ j = y := by
  have a : i = x := by
    rcases Nat.le_total (F.depth (g.block x)) (F.depth (g.block i)) with le|le
    · apply top F hi hx le
      intro l hl ho
      have h := d l hl
      rw [off F hj (by omega) sep.1 l hl ho,off F hy (by omega) sep.2.1 l hl ho] at h
      omega
    · symm
      apply top F hx hi le
      intro l hl ho
      have h := d l hl
      rw [off F hj (by omega) sep.2.2.1 l hl ho,off F hy (by omega) sep.2.2.2 l hl ho] at h
      omega
  refine ⟨a,identified F hj hy ?_⟩
  intro l hl
  have h := d l hl
  rw [a] at h
  omega

theorem central (e : Bridge F G f X Y x y)
    (separate : ∀ i ∈ X, ∀ j ∈ Y, f.label i → f.label j → g.block i ≠ g.block j) :
    ParityBRSweepArms.Central G f X Y x y := by
  intro i ix j jy li lj edge
  obtain ⟨hi,hj⟩ := e.send _ ix _ jy li lj edge
  obtain ⟨hx,hy⟩ := e.send _ e.fromL.1 _ e.fromR.1 e.fromL.2 e.fromR.2 e.edge
  have eq := e.equal _ ix _ jy li lj edge
  let p := paths F
  have val : ∀ z, g.role z = .plus → code (p.coeff z) F.ls = F.value (g.h z) := p.price
  have diff : code (p.coeff i) F.ls - code (p.coeff x) F.ls =
      code (p.coeff y) F.ls - code (p.coeff j) F.ls := by
    rw [val _ hi,val _ hx,val _ hy,val _ hj]; omega
  have d := recover (p.bounded _ hi) (p.bounded _ hx) (p.bounded _ hy)
      (p.bounded _ hj) F.ls diff
  have ij := separate _ ix _ jy li lj
  have iy := separate _ ix _ e.fromR.1 li e.fromR.2
  have xj := separate _ e.fromL.1 _ jy e.fromL.2 lj
  have xy := separate _ e.fromL.1 _ e.fromR.1 e.fromL.2 e.fromR.2
  rcases Nat.le_total (max (F.depth (g.block j)) (F.depth (g.block y)))
    (max (F.depth (g.block i)) (F.depth (g.block x))) with le|le
  · exact arm F hi hx hj hy ⟨ij,iy,xj,xy⟩ le d
  · exact (arm F hj hy hi hx ⟨ij.symm,xj.symm,iy.symm,xy.symm⟩ le (by
      intro l hl
      have h := d l hl
      change p.coeff j l - p.coeff y l = p.coeff x l - p.coeff i l
      omega)).symm


open ParityPD ParityBRPath ParityBRRoute ParityBRSecond ParityBRSweepArms
variable {W J L K B : List V} {boundary : V → Prop} {v u : V} {time : Nat}

theorem ap3 [DecidableEq V] (scene : Scene G f) (dict : Dictionary G f W)
    {other : V → Prop}
    (a : Route f G W boundary (prior_to f time) J v L x)
    (b : Route f G W other (prior_to f time) K u B y)
    (oJ : f.output J) (eJ : J.getLast? = some v)
    (oK : f.output K) (eK : K.getLast? = some u)
    (inc : (J ++ L) ++ (K ++ B) ⊆ W) (nd : ((J ++ L) ++ (K ++ B)).Nodup)
    (separate : ∀ i ∈ J ++ L, ∀ j ∈ K ++ B, f.label i → f.label j → g.block i ≠ g.block j)
    (edge : Bridge F G f (J ++ L) (K ++ B) x y) :
    ParityBR.Unique G (fun i => i ∈ (J ++ L) ++ (K ++ B)) := by
  obtain ⟨l,r,dis⟩ := List.nodup_append.mp nd
  have left : J ++ L ⊆ W := fun _ hi => inc (List.mem_append.mpr (.inl hi))
  have right : K ++ B ⊆ W := fun _ hi => inc (List.mem_append.mpr (.inr hi))
  have key : Central G f (J ++ L) (K ++ B) x y :=
    central F edge separate
  exact induct_pair scene x y key edge.edge _
    (meeting_arm dict a oJ eJ l left right (fun i h t => dis i h i t rfl))
    (meeting_arm dict b oK eK r right left (fun i h t => dis i t i h rfl))
    (fun _ h => h) (fun _ h => h) nd rfl

#print axioms off
#print axioms top
#print axioms arm
#print axioms central
#print axioms ap3
end ParityBRDeepest
