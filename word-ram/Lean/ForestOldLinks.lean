import ForestPassive

/-!
At the collision price, no old link into a passive real receiver
outside the merged unit changes, even by scalar cancellation.
This includes both pivot orientations. The claim is equality of
the entries themselves and does not assume they are nonzero.
-/
namespace ForestLine
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ForestPassive ForestLine.Executable ParityInsert ParityProjection
variable {F P : Type} [Field F]

theorem fixedEntries {M : Nat → Nat → F} {U : Nat → Bool} {i j p g d b : Nat}
    (hi : i ≠ d ∧ i ≠ b) (hj : j ≠ d ∧ j ≠ b) (out : U j = false)
    (clear : ¬(Touch M j g ∧ Touch M p i)) :
    create false U U M p g d b i j = M i j ∧
    create false U U M p g d b j i = M j i := by
  constructor
  · simp only [create,Bool.false_eq_true,↓reduceIte,ParityInsert.border,ite_eq_right hi.1,
      ite_eq_right hj.2,alpha,out]
    grind
  simp only [create,Bool.false_eq_true,↓reduceIte,ParityInsert.border,ite_eq_right hj.1,ite_eq_right hi.2]
  by_cases nz : M j g ≠ 0
  · have e : M p i = 0 := Classical.byContradiction (fun f => clear ⟨.inl nz,.inl f⟩)
    simp only [alpha,e,Field.div_eq_mul_inv]
    split <;> grind
  have e : M j g = 0 := Classical.byContradiction (fun h => nz h)
  simp only [external,e,out]
  grind

namespace Post
variable {u : Input F P}
  [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  {w : Certificate u sc t z} {q : Post w} {x y k g : Nat}
  {c : Choice} {r : Axis u t z}

theorem unavailable (ing : q.lines (g/2)) (pg : q.gate = some g) :
    (frame u t.B z.h z.forest).role g ≠ .plus := by
  intro plus
  have l := q.edit.retains ⟨g,plus⟩ ing
  exact ((q.exactLive g).mp l).2 pg

theorem noMixed (strict : Gap u t z.h z.forest)
    (pg : q.gate = some g) (ing : q.lines (g/2))
    (away : ¬q.lines (r.val/2)) (piv : z.h r.val + z.h g = 0)
    (inside : q.lines (x/2)) (outside : ¬q.lines (y/2))
    (passive : (frame u t.B z.h z.forest).role y ≠ .plus)
    (zero : z.h x + z.h y = 0) : ¬(Touch t.M y g ∧ Touch t.M r.val x) := by
  rintro ⟨yg,rx⟩
  have pos := strict y g passive (unavailable ing pg) (fun e => outside (e.symm ▸ ing)) yg
  have nn := previousSlack w rx (fun e => away (e.symm ▸ inside))
  grind

theorem passiveEntries (strict : Gap u t z.h z.forest) (ok : Prepared q)
    (hx : x/2 ∈ ids u) (hy : y/2 ∈ ids u) (out : ¬q.lines (y/2))
    (passive : (frame u t.B z.h z.forest).role y ≠ .plus)
    (zero : z.h x + z.h y = 0) :
    q.table x y = t.M x y ∧ q.table y x = t.M y x := by
  by_cases hx' : q.lines (x/2)
  · cases ok with
    | source p => rw [table,p]; exact ⟨rfl,rfl⟩
    | normal r g pr pg away ing _ piv _ =>
      have clean := noMixed strict pg ing away piv hx' out passive zero
      by_cases row : r.val ∈ t.B
      · simp only [table,pr,pg,ite_eq_left row]
        exact fixedEntries (fresh hx) (fresh hy) (outside out) clean
      simp only [table,pr,pg,ite_eq_right row,transpose]
      have b := fixedEntries (M:=ParityProjection.turn t.M) (p:=r.val) (g:=g) (fresh hx) (fresh hy)
        (outside out) (fun f => clean ⟨f.1.symm,f.2.symm⟩)
      exact b.symm
  exact ⟨q.outsideTable hx hy hx' out,q.outsideTable hy hx out hx'⟩

theorem oldAnchor (v : ParityPriceEvent.Valid u sc t) (h : Readout c q)
    (strict : Gap u t z.h z.forest) (old : z.forest.parent k = some x)
    (outside : ¬q.lines k) :
    q.Anchor (Executable.start u t z c) x (z.forest.gate k) := by
  obtain ⟨mem,no,eq,contact,parent,depth⟩ := w.law.ok _ _ old
  have hx := ((plus u t.B z.h z.forest _).mp parent).1
  have diff : x/2 ≠ z.forest.gate k / 2 := by
    intro e
    rw [e,eq] at depth
    exact Nat.lt_irrefl _ depth
  have hy : z.forest.gate k / 2 ∈ ids u := eq.symm ▸ mem
  have ny : ¬q.lines (z.forest.gate k / 2) := eq.symm ▸ outside
  have gate : (frame u t.B z.h z.forest).role (z.forest.gate k) ≠ .plus := by
    rw [ne_eq,plus,eq,no]
    simp
  have sender : (frame u t.B z.h z.forest).role (mate (z.forest.gate k)) = .plus := by
    rw [plus,(partner _).1,eq,old]
    exact ⟨mem,.inr ⟨by simp,(partner _).2.symm⟩⟩
  obtain ⟨adj,zero⟩ := (ParityPricePlain.crossing u diff).mp contact
  have env := startMarket h v
  have child := env.pattern.keep _ (.inr sender)
  have live := env.pattern.keep _ (.inr parent)
  have dead : z.forest.gate k / 2 ∉ (Executable.start u t z c).L :=
    (partner _).1 ▸ (env.pattern.axes _ child).2
  have ext : ¬q.grouped (z.forest.gate k) := fun h =>
    (h.resolve_left ny).2.elim (fresh hy).1 (fresh hy).2
  refine ⟨live,child,fun a => (env.pattern.pair hy ny (by rw [eq,no]) dead).mp a child,dead,
    ext,⟨diff,fun e => ext e.2⟩,?_,?_⟩
  · obtain ⟨fwd,rev⟩ := passiveEntries strict h.chosen.ready hx hy ny gate zero
    rw [Touch,fwd,rev]
    exact adj.imp (fun m => m.2.2) (fun m => m.2.2)
  rw [Executable.startEq h]
  change q.reduced x + q.reduced (z.forest.gate k) = 0
  rw [q.oldHeight hx,q.oldHeight hy,zero]

theorem atCapture {b : Capture P} (enc : ParityEncounter.run u sc = .merge t z)
    (h : Readout c q) (tr : q.Trail (Executable.start u t z c) b)
    (old : z.forest.parent k = some x) (outside : ¬q.lines k) :
    q.Anchor b.state x (z.forest.gate k) := by
  have ans := ParityEncounter.progress u sc
  rw [enc] at ans
  exact (oldAnchor ans.1.1 h (actualGap u sc enc) old outside).through tr

theorem Chronicle.oldLink {s : Pulse P} (ch : q.Chronicle c s)
    (strict : Gap u t z.h z.forest) (old : z.forest.parent k = some x)
    (outside : ¬q.lines k) : q.Anchor s x (z.forest.gate k) := by
  induction ch with
  | seed v h => exact oldAnchor v h strict old outside
  | dial _ _ ih => exact ih.increased
  | attach _ _ hg ih => exact ih.later hg

theorem Chronicle.durable {s : Pulse P} (ch : q.Chronicle c s)
    (enc : ParityEncounter.run u sc = .merge t z) (old : z.forest.parent k = some x)
    (outside : ¬q.lines k) : (q.marketGraph s).edge x (z.forest.gate k) :=
  (ch.oldLink (actualGap u sc enc) old outside).tight ch.market


#print axioms fixedEntries
#print axioms unavailable
#print axioms noMixed
#print axioms passiveEntries
#print axioms oldAnchor
#print axioms atCapture
#print axioms Chronicle.oldLink
#print axioms Chronicle.durable
end Post
end ForestLine
