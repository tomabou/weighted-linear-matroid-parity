import ParityConnectPivot

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Extend the BR4 or source witness Z to its old interior U, by inserting
the missing old dummy pairs. Each inserted tip is forced by BT2. -/
namespace ParityConnectPad
open Lean.Grind ParityBud ParityPeelPass ParityGateSum ParityFixDual ParityNonzero
open ParityBR hiding Gate inside before
variable {V K F P : Type} {G : Graph V} {x y : V} {s : V → Prop} {p : Gate V}

theorem pair (xy : G.edge x y) (yx : G.edge y x) (ne : x ≠ y) :
    Unique G (fun i => i = x ∨ i = y) := by
  classical
  let f := fun i => if i = x then y else x
  have a : f x = y := if_pos rfl
  have b : f y = x := if_neg (Ne.symm ne)
  refine ⟨f,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · intro i hi
    rcases hi with rfl|rfl <;> grind
  · intro i hi
    rcases hi with rfl|rfl <;> grind
  · intro i hi
    rcases hi with rfl|rfl <;> grind
  · intro i hi
    rcases hi with rfl|rfl <;> grind
  · intro c hc i j hi hj
    rcases hi.1 with h|h <;> rcases hj.1 with u|u <;> grind
  · intro n ok i hi
    have := ok.maps i hi
    have := ok.non i hi
    rcases hi with rfl|rfl <;> grind

theorem attach (base : Unique G s) (nx : ¬s x) (ny : ¬s y) (ne : x ≠ y)
    (xy : G.edge x y) (yx : G.edge y x)
    (forced : (∀ i, s i → ¬G.edge x i) ∨ (∀ i, s i → ¬G.edge y i))
    (comp : Compatible G (fun i => i = x ∨ i = y) s) :
    Unique G (fun i => i = x ∨ i = y ∨ s i) := by
  let q := fun i => i = x ∨ i = y
  let live := fun i => i = x ∨ i = y ∨ s i
  have dis : ∀ i, q i → ¬s i := by unfold q; grind
  have union : ∀ i, live i ↔ q i ∨ s i := by unfold q live; grind
  apply combine dis union comp _ (pair xy yx ne) base
  intro m h
  have hx : live x := .inl rfl
  have hy : live y := .inr (.inl rfl)
  have e : m x = y := by
    rcases forced with a|b
    · have r := h.maps x hx
      have n := h.non x hx
      have m₁ := h.edge x hx
      exact ((r.resolve_left (Ne.symm n))).resolve_right (fun e => a _ e m₁)
    · have r := h.maps y hy
      have n := h.non y hy
      have m₁ := h.edge y hy
      have w : m y = x := r.resolve_right
        (fun e => b _ (e.resolve_left (Ne.symm n)) m₁)
      exact (congrArg m w.symm).trans (h.inv y hy)
  have f : m y = x := (congrArg m e.symm).trans (h.inv x hx)
  have segment : Match G q m := by
    apply restrict h (fun i t => (union i).mpr (.inl t))
    intro i hi
    rcases hi with rfl|rfl
    · exact .inr e
    · exact .inl f
  exact ⟨segment,complement h segment dis union⟩

variable [Field F] [IntModule P] [LE P] [LT P]
    {M : V → V → F} {R C Z : List V} {ps : List (Gate V)}
    (d : ParityTight.Dual G (edge M R C) K P)

theorem padPair (base : Unique G s) (nx : ¬s p.row) (ny : ¬s p.col)
    (dis : ∀ i ∈ R, i ∉ C) (r : p.row ∈ R) (c : p.col ∈ C)
    (sh : Shape d.S d.cs p) (ok : Secure M p)
    (df : sep d.S d.q d.cs p.row p.col = d.h p.row + d.h p.col)
    (ext : ∀ i, s i → ¬inside p i) :
    Unique G (fun i => i = p.row ∨ i = p.col ∨ s i) := by
  have xy : G.edge p.row p.col := (d.edge _ _).mpr ⟨.inl ⟨r,c,ok.1⟩,df⟩
  have yx : G.edge p.col p.row := (d.edge _ _).mpr ⟨.inr ⟨r,c,ok.1⟩,by
    rw [ParityTight.sep_symm,df]; grind⟩
  apply attach base nx ny (fun h => dis _ r (h.symm ▸ c)) xy yx
  · have a := ok.2
    cases h : p.tipRow
    · right
      intro i hi e
      rcases ((d.edge _ _).mp e).1 with t|t
      · exact dis _ t.1 c
      · rw [h] at a
        have v := ext i hi
        unfold inside at v
        rw [h] at v
        have w : COk M p := a
        exact t.2.2 (w i (by grind) (fun eq => nx (eq ▸ hi)))
    · left
      intro i hi e
      rcases ((d.edge _ _).mp e).1 with t|t
      · rw [h] at a
        have v := ext i hi
        unfold inside at v
        rw [h] at v
        have w : ROk M p := a
        exact t.2.2 (w i (by grind) (fun eq => ny (eq ▸ hi)))
      · exact dis _ r t.2.1
  · intro t ht
    obtain ⟨k,hk,_,rfl⟩ := (d.pos t).mp ht
    by_cases e : d.S k p.row = d.S k p.col
    · left
      intro i j hi hj
      rcases hi with h|h <;> rcases hj with u|u <;> grind
    · right
      intro i j hi hj
      have a := sh _ hk e i
      have b := sh _ hk e j
      have ai := ext _ hi
      have bj := ext _ hj
      unfold inside at ai bj
      cases t : p.tipRow <;> cases v : d.S k p.row <;> grind

theorem complete (base : Unique G (fun i => i ∈ Z)) (nd : (ends (wires ps)++Z).Nodup)
    (dis : ∀ i ∈ R, i ∉ C)
    (ord : ps.Pairwise Before)
    (onBoard : ∀ p ∈ ps, p.row ∈ R ∧ p.col ∈ C)
    (sh : ∀ p ∈ ps, Shape d.S d.cs p) (ok : ∀ p ∈ ps, Secure M p)
    (df : ∀ p ∈ ps, sep d.S d.q d.cs p.row p.col = d.h p.row + d.h p.col)
    (ext : ∀ p ∈ ps, ∀ i ∈ Z, ¬inside p i) :
    Unique G (fun i => i ∈ ends (wires ps)++Z) := by
  induction ps with
  | nil => exact base
  | cons p ps ih =>
    change (p.row :: p.col :: (ends (wires ps) ++ Z)).Nodup at nd
    obtain ⟨nx,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨ny,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨prior,rest⟩ := List.pairwise_cons.mp ord
    have old := ih nd rest
      (fun t h => onBoard t (List.mem_cons_of_mem _ h))
      (fun t h => sh t (List.mem_cons_of_mem _ h))
      (fun t h => ok t (List.mem_cons_of_mem _ h))
      (fun t h => df t (List.mem_cons_of_mem _ h))
      (fun t h => ext t (List.mem_cons_of_mem _ h))
    change Unique G (fun i => i ∈ p.row :: p.col :: (ends (wires ps) ++ Z))
    simp only [List.mem_cons]
    obtain ⟨r,c⟩ := onBoard p List.mem_cons_self
    apply padPair d old (fun e => nx (List.mem_cons_of_mem _ e)) ny dis r c
      (sh _ List.mem_cons_self) (ok _ List.mem_cons_self) (df _ List.mem_cons_self)
    intro i hi
    rcases List.mem_append.mp hi with e|e
    · obtain ⟨p₀,hp₀,m⟩ := ParityTight.ends_iff.mp e
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hp₀
      rcases m with rfl|rfl
      · exact (prior _ ht).outR
      · exact (prior _ ht).outC
    · exact ext _ List.mem_cons_self _ e

/-- The old core for a source endpoint can be an empty list, a self-edge,
or the initial two branches. Normal cores are BR4 instances. -/
inductive Core (G : Graph V) : List V → Prop where
  | empty : Core G []
  | pairEdge (x y : V) (xy : G.edge x y) (yx : G.edge y x) (ne : x ≠ y) : Core G [x,y]
  | branches {f : ParityPD.Frame V} {X Y : List V} (r : ParityAugment.Route G f X Y) :
      Core G (X++Y)
  | removed {L Z : List V} {v : V} (hv : v ∈ L)
      (br4 : Unique G (fun i => i ∈ L ∧ i ≠ v))
      (layout : ∀ i, i ∈ Z ↔ i ∈ L ∧ i ≠ v) : Core G Z

theorem core (c : Core G Z) (nd : Z.Nodup) : Unique G (fun i => i ∈ Z) := by
  cases c with
  | empty => exact ⟨id,⟨by simp,by simp,by simp,by simp,by simp [ParityBR.Few]⟩,by simp⟩
  | pairEdge x y xy yx ne => simpa using pair xy yx ne
  | branches r => exact ParityAugment.path r nd
  | removed _ b e => simp only [e]; exact b

def Padded (d : ParityTight.Dual G (edge M R C) K P) (vs : List V) :=
  ∃ Z ps, Core G Z ∧ vs.Perm (ends (wires ps)++Z) ∧ ps.Pairwise Before ∧
    (∀ p ∈ ps, p.row ∈ R ∧ p.col ∈ C) ∧
    (∀ p ∈ ps, Shape d.S d.cs p) ∧ (∀ p ∈ ps, Secure M p) ∧
    (∀ p ∈ ps, sep d.S d.q d.cs p.row p.col = d.h p.row + d.h p.col) ∧
    (∀ p ∈ ps, ∀ i ∈ Z, ¬inside p i)

theorem interior {vs : List V} (nd : vs.Nodup) (dis : ∀ i ∈ R, i ∉ C)
    (h : Padded d vs) : Unique G (fun i => i ∈ vs) := by
  obtain ⟨Z,ps,c,eq,ord,onBoard,sh,ok,df,ext⟩ := h
  have n := eq.nodup_iff.mp nd
  have p := complete d (core c (List.nodup_append.mp n).2.1) n dis ord onBoard sh ok df ext
  have same : (fun i => i ∈ vs) = (fun i => i ∈ ends (wires ps)++Z) :=
    funext fun _ => propext eq.mem_iff
  rwa [same]

#print axioms pair
#print axioms attach
#print axioms padPair
#print axioms complete
#print axioms core
#print axioms interior
end ParityConnectPad
