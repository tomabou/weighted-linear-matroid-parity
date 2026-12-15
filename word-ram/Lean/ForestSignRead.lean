import ForestFullFold

/-! Recover the *physical* normal-line sign of the first compressed
block. The first-edit interface stored only pairwise sign agreement.
No access to the particular proof of its existence is necessary. -/
namespace ForestLine.Post
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ForestChain ForestLine.Executable ParityRoute ParityPriceRead
variable {F P : Type} {u : Input F P}
  [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  {w : Certificate u sc t z} {q : Post w} {k : Nat}

theorem initialOwner (m : q.lines k) : ∃ x : Axis u t z, x.val/2 = k := by
  obtain ⟨mk,s⟩ := q.reached k m
  obtain ⟨x,eq,ne⟩ : ∃ x, x/2 = k ∧ x ≠ z.forest.gate k := by
    by_cases a : 2*k = z.forest.gate k
    · exact ⟨2*k+1,by omega,by omega⟩
    exact ⟨2*k,by omega,a⟩
  refine ⟨⟨x,(plus u t.B z.h z.forest x).mpr ?_⟩,eq⟩
  rw [eq]
  exact ⟨mk,s.imp_right (fun p => ⟨p,ne⟩)⟩

theorem ownerTag (m : q.lines k) (x : Axis u t z) (eq : x.val/2 = k)
    (ns : source t.B k = false) :
    q.node.live x.val ∧ q.node.tag x.val k = coeff t.B k := by
  have on : q.node.live x.val := q.edit.retains x (show q.lines (x.val/2) from eq.symm ▸ m)
  let e : q.point := .inr ⟨x.val,on⟩
  have ma : ((old w).owns ((old w).unit x) k) := by
    change k = x.val/2 ∧ (source t.B (x.val/2) = true ∨ z.forest.parent (x.val/2) ≠ none)
    rw [eq]
    exact ⟨rfl,(q.reached k m).2⟩
  have b := (old w).encode (ForestPlain.steps w.law w.form) x
  have c := q.forest.encode (q.edit.prices (ForestPlain.steps w.law w.form) q.price) e
  have tag : code ((old w).digit x) (ids u) = code (q.forest.digit e) (ids u) :=
    (ParityPriceRead.decode sc b).symm.trans (ParityPriceRead.decode sc c)
  have a := ForestDigits.sumCode ((old w).bounded x) ((old w).bounded x)
    (q.forest.bounded e) ((old w).bounded x)
    (ls:=ids u) (congrArg (fun i => i + code ((old w).digit x) (ids u)) tag)
    k (q.reached k m).1
  have eq' : q.forest.digit e k = (old w).digit x k := by omega
  rw [q.forest.here e _ m,(old w).here x _ ma] at eq'
  refine ⟨on,eq'.trans ?_⟩
  change ForestPlain.piece t.B x.val k = _
  simp only [ForestPlain.piece,eq,ns,Bool.false_eq_true,ite_false,digit,ite_true,coeff]

theorem certifySigns (ready : Prepared q) (pr : q.parent ≠ none) :
    q.node.Normal (coeff t.B) := by
  cases ready with
  | source e => contradiction
  | normal r _ p _ _ _ _ _ ns =>
    intro i m
    have f := q.node.good i m
    refine ⟨f.live,?_,f.small⟩
    intro j ne
    obtain ⟨line,mem,_⟩ := f.used j ne
    obtain ⟨x,e⟩ := initialOwner line
    obtain ⟨on,tag⟩ := ownerTag line x e (ns _ line)
    have nz := ForestPlain.visible (B:=t.B) x.val
    change ForestPlain.piece t.B x.val (x.val/2) ≠ 0 at nz
    simp only [ForestPlain.piece,e,ns _ line,Bool.false_eq_true,ite_false,digit] at nz
    refine ⟨line,mem,(q.edit.signs r p i x.val m on j ne ?_).trans tag⟩
    rw [tag]
    exact nz

#print axioms initialOwner
#print axioms ownerTag
#print axioms certifySigns

end ForestLine.Post
