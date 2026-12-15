import ForestGap
/-!
# Passive separation through the entire fold

If a passive site survives, it was outside the folded region.
If it is new, it is the new bud; its only possible old external
contacts are literal copies of contacts of the former entrance.
Thus strict separation survives a fold with zero elapsed time.
-/
namespace ForestLine.Executable.Book
open Lean.Grind ParityCode ParityPrice ParityGuard ParityExplore
variable {F P : Type} [Field F] [IntModule P] [LE P] [LT P]
  {s : Book P} {sc : Scalars P} {p : Panel F (Lex P)} {u : Input F P}
  {t d r i j x y : Nat} {c : Cutout}

def branch (p : Panel F (Lex P)) (c : Cutout) (t d : Nat) :=
  (Shelf.fromPanel p).applyClip (c.atPanel p t d)

def Survived (s : Book P) (p : Panel F (Lex P)) (c : Cutout) (t d i : Nat) :=
  (s.bind p).Passive (ParityExplore.axis p) i ∧
  p.g.block i ∉ c.keys p.g.block ∧ (c.atPanel p t d).inside i = false ∧
  ((s.bind p).fold c t d).g.h i = p.g.h i ∧
  ((s.bind p).fold c t d).g.block i = p.g.block i

omit [LT P] in
theorem passiveClass (h : (s.bind p).Catalogue sc) (a : s.Covered p)
    (f : Fork p.units x y c) (z : (Shelf.fromPanel p).Fresh (c.atPanel p t d))
    (m : ((s.bind p).fold c t d).Passive (branch p c t d).axes i) :
    (i = d ∧ ∃ r, c.parent p.g.block p.units.prev = some r) ∨ s.Survived p c t d i := by
  have plan := h.plan rfl rfl f (a.free z)
  have ax := (Shelf.axisRead (s:=Shelf.fromPanel p) (d:=c.atPanel p t d) (x:=i)).mp m.1
  have neither (ne : i ≠ d) (hi : (s.bind p).activeKey c (p.g.block i)) : False := by
    have off : ¬(s.bind p).keep c i := fun v => m.2.2 ((plan.plus h i).mpr (.inl v))
    rcases m.2.1 with cand|idle
    · have hix : (s.bind p).activeKey c ((s.bind p).g.block i) := hi
      simp only [fold,ite_eq_right ne,kept,ite_eq_left hix,decide_eq_true_eq] at cand
      exact off cand
    change (if i=t ∨ i=d then Role.minus else if (s.bind p).activeKey c (p.g.block i) then
      if (s.bind p).keep c i then .plus else .minus else p.g.role i) = .idle at idle
    rw [ite_eq_left hi,ite_eq_right off] at idle
    simp at idle
  by_cases e : i = d
  · left
    refine ⟨e,?_⟩
    subst i
    exact Option.ne_none_iff_exists'.mp ((ax.resolve_left z.2.1).1)
  have off : ¬(s.bind p).activeKey c (p.g.block i) := neither e
  have cand : ((s.bind p).fold c t d).candidate i = (s.bind p).candidate i := by
    change (if i=d then _ else if (s.bind p).activeKey c (p.g.block i) then _ else _) = _
    rw [ite_eq_right e,ite_eq_right off]
  have ne : i ≠ t := by
    intro eq
    subst i
    rcases m.2.1 with v|v
    · exact Bool.false_ne_true (plan.free.1.symm.trans (cand.symm.trans v))
    · simp only [fold,true_or,↓reduceIte] at v
      contradiction
  have before : i ∈ ParityExplore.axis p := ax.resolve_right
    (fun v => v.2.elim ne e)
  have role : ((s.bind p).fold c t d).g.role i = (s.bind p).g.role i := by
    change (if i=t ∨ i=d then _ else if (s.bind p).activeKey c (p.g.block i) then _ else _) = _
    rw [ite_eq_right (show ¬(i=t ∨ i=d) from _root_.not_or.mpr ⟨ne,e⟩),ite_eq_right off]
  have old := m.2
  rw [cand,role] at old
  have no : p.g.block i ∉ c.keys p.g.block := off
  right
  refine ⟨⟨before,old⟩,no,?_,?_,?_⟩
  · exact Bool.eq_false_iff.mpr (fun i => no ((Shelf.inside z before).mp i))
  · simp only [fold,bind,ite_eq_right ne,ite_eq_right e]
  · simp only [fold,bind,ite_eq_right (_root_.not_or.mpr ⟨ne,e⟩ : ¬(i=t ∨ i=d)),
      Cutout.fuse]
    exact ite_eq_right no

theorem mouthPassive (h : (s.bind p).Catalogue sc) (a : s.Covered p)
    (align : s.Agrees p) (f : Fork p.units x y c)
    (before : c.parent p.g.block p.units.prev = some r) :
    (s.bind p).Passive (ParityExplore.axis p) (p.atlas.gate c.neck) := by
  have pr := f.root.2.2.trans before
  rw [←align _ _ f.root.1 pr]
  have raw := h.entrance f.root.1 pr
  exact ⟨a _ raw.1,.inl raw.1,(h.parent _ _ f.root.1 pr).2.2.1⟩

theorem budPrice (h : (s.bind p).Catalogue sc) (a : s.Covered p)
    (align : s.Agrees p) (f : Fork p.units x y c)
    (z : (Shelf.fromPanel p).Fresh (c.atPanel p t d))
    (before : c.parent p.g.block p.units.prev = some r) :
    ((s.bind p).fold c t d).g.h d = p.g.h (p.atlas.gate c.neck) := by
  have plan := h.plan rfl rfl f (a.free z)
  have step := align _ _ f.root.1 (f.root.2.2.trans before)
  simp only [fold,ite_eq_right (Ne.symm plan.free.2.2),↓reduceIte,mouth,bind,step]

theorem budContact (h : (s.bind p).Catalogue sc) (a : s.Covered p)
    (align : s.Agrees p) (f : Fork p.units x y c) (v : Valid u p)
    (z : (Shelf.fromPanel p).Fresh (c.atPanel p t d))
    (gap : (s.bind p).Gap (ParityExplore.axis p) p.M)
    (before : c.parent p.g.block p.units.prev = some r)
    (sur : s.Survived p c t d i)
    (edge : Touch (branch p c t d).M i d) :
    0 < ((s.bind p).fold c t d).g.h i + ((s.bind p).fold c t d).g.h d := by
  obtain ⟨old,off,_,price,_⟩ := sur
  have back : Touch p.M i (p.atlas.gate c.neck) :=
    Shelf.copiedBud (Shelf.valid v).2 z old.1 before edge
  rw [price,budPrice h a align f z before]
  exact gap i _ old (mouthPassive h a align f before)
    (fun eq => off (eq.symm ▸ (f.neck before).1)) back

theorem preserve (h : (s.bind p).Catalogue sc) (a : s.Covered p)
    (align : s.Agrees p) (f : Fork p.units x y c) (v : Valid u p)
    (z : (Shelf.fromPanel p).Fresh (c.atPanel p t d))
    (gap : (s.bind p).Gap (ParityExplore.axis p) p.M) :
    ((s.bind p).fold c t d).Gap (branch p c t d).axes (branch p c t d).M := by
  intro i j pi pj off edge
  rcases passiveClass h a f z pi with ⟨rfl,r,pr⟩|oldI <;>
    rcases passiveClass h a f z pj with ⟨rfl,s',ps⟩|oldJ
  · exact False.elim (off rfl)
  · rw [AddCommMonoid.add_comm]
    exact budContact h a align f v z gap pr oldJ edge.symm
  · exact budContact h a align f v z gap ps oldI edge
  obtain ⟨oi,_,mi,ui,gi⟩ := oldI
  obtain ⟨oj,_,mj,uj,gj⟩ := oldJ
  unfold Outside at off
  rw [gi,gj] at off
  rw [ui,uj]
  exact gap i j oi oj off (Shelf.behind z oi.1 oj.1 mi mj edge)

omit [LT P] in
theorem coverFold (h : (s.bind p).Catalogue sc) (a : s.Covered p)
    (f : Fork p.units x y c) (z : (Shelf.fromPanel p).Fresh (c.atPanel p t d))
    {i : Nat} (k : ((s.bind p).fold c t d).candidate i = true) :
    i ∈ (branch p c t d).axes := by
  apply Shelf.axisRead.mpr
  by_cases e : i = d
  · subst i
    have pr : (s.bind p).before c ≠ none := by
      simpa only [fold,↓reduceIte,Option.isSome_iff_ne_none] using k
    exact .inr ⟨pr,.inr rfl⟩
  have p0 := h.plan rfl rfl f (a.free z)
  exact .inl (a _ (((p0.named e).mp k).elim And.left And.left))

def Links (s : Book P) (M : Nat → Nat → F) :=
  ∀ a r, s.g.role a = .plus → s.prev (s.g.block a) = some r →
    Touch M r (s.gate (s.g.block a))

theorem gateUsed (h : (s.bind p).Catalogue sc) (a : s.Covered p)
    (align : s.Agrees p) (sx : p.g.role x = .plus)
    (pr : p.units.prev (p.g.block x) = some r) :
    (s.bind p).Passive (ParityExplore.axis p) (p.atlas.gate x) := by
  rw [←align _ _ sx pr]
  have raw := h.entrance sx pr
  exact ⟨a _ raw.1,.inl raw.1,(h.parent _ _ sx pr).2.2.1⟩

variable [Std.IsLinearOrder P] [OrderedAdd P]

theorem noMixed (h : (s.bind p).Catalogue sc) (a : s.Covered p)
    (align : s.Agrees p) (f : Fork p.units x y c) (v : Valid u p)
    (gap : (s.bind p).Gap (ParityExplore.axis p) p.M)
    (si : p.g.role i = .plus) (out : p.g.block i ∉ c.keys p.g.block)
    (pr : p.units.prev (p.g.block i) = some r) :
    ∀ z, Fork.Exception p c x y i r z → False := by
  intro z e
  have left := gateUsed h a align si pr
  have right := mouthPassive h a align f e.pivot
  have off : Outside p.g (p.atlas.gate i) (p.atlas.gate c.neck) :=
    fun eq => out (((oldGate si pr).1.symm.trans eq).symm ▸ (f.neck e.pivot).1)
  have gt := gap _ _ left right off (touched e.across)
  change 0 < p.g.h (p.atlas.gate i) + p.g.h (p.atlas.gate c.neck) at gt
  rw [crosses v off e.across] at gt
  grind only

variable [DecidableEq F] [DecidableEq P]

theorem allParents (h : (s.bind p).Catalogue sc) (a : s.Covered p)
    (align : s.Agrees p) (f : Fork p.units x y c) (v : Valid u p)
    (hit : meet p = some (x,y)) (z : (Shelf.fromPanel p).Fresh (c.atPanel p t d))
    (gap : (s.bind p).Gap (ParityExplore.axis p) p.M) :
    ((s.bind p).fold c t d).Links (branch p c t d).M := by
  intro i r si pr
  have plan := h.plan rfl rfl f (a.free z)
  by_cases center : ((s.bind p).fold c t d).g.block i = (s.bind p).tipKey c
  · rw [center] at pr ⊢
    have pr' : (s.bind p).before c = some r := by
      simpa only [fold,↓reduceIte] using pr
    rw [show ((s.bind p).fold c t d).gate ((s.bind p).tipKey c) = d from ite_eq_left rfl]
    exact f.newBud v z pr'
  have point := (plan.plus h i).mp si
  have cand := point.elim (fun a => a.1) h.candidate
  have block := plan.oldKey cand
  have no : ¬ (s.bind p).activeKey c ((s.bind p).g.block i) := fun act =>
    center (block.trans ((plan.keyTest i).mpr act))
  have sender := point.resolve_left (fun e => no e.2.1)
  have fixed : ((s.bind p).fold c t d).g.block i = (s.bind p).g.block i :=
    block.trans (ite_eq_right no)
  have prev : p.units.prev (p.g.block i) = some r :=
    (show ((s.bind p).fold c t d).prev (((s.bind p).fold c t d).g.block i) =
      p.units.prev (p.g.block i) from
        (ite_eq_right center).trans (congrArg (s.bind p).prev fixed)).symm.trans pr
  have gate : ((s.bind p).fold c t d).gate (((s.bind p).fold c t d).g.block i) =
      p.atlas.gate i :=
    (ite_eq_right center).trans ((congrArg (s.bind p).gate fixed).trans (align i r sender prev))
  rw [gate]
  exact f.oldContact v hit z sender no prev (noMixed h a align f v gap sender no prev)

#print axioms passiveClass
#print axioms mouthPassive
#print axioms budPrice
#print axioms budContact
#print axioms preserve
#print axioms coverFold
#print axioms gateUsed
#print axioms noMixed
#print axioms allParents
end ForestLine.Executable.Book
