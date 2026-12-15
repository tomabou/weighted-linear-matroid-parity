import BoardQueue
/-! Source endpoints still split after the first actual augmentation
cannot have been visited. The proof uses the generated sender arms
rather than assuming an arbitrary AP1 exchange avoids whole sources. -/
namespace BoardUntouched
open Lean.Grind ParityCode ParityBud ParityBridge ParityCollision ParityPad ParityPrice
  ParityInvariant ForestLine.Executable BoardOrigin BoardScope RebuildGeometry
  RebuildLive RebuildMachine RebuildRep RebuildSupport BoardRead BoardQueue
  ParityGrowthSolve ParityDefect ParityGrowth ParityGrowthLift
  ParitySenderTrack ParityPriceMotion

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] {u : Input F P} {sc : Scalars P}
  {a : Proposal F (Lex P)} {t : ParityInit.Table Nat F} {z : Result P}
  {e : Nat × Nat} {x y k : Nat}

theorem priceEq (h : Concrete u sc a) (i : Nat) (m : i ∈ ends (lines u)) :
    ParityPivotDual.col a.B' a.signed i = ParityPivotDual.col a.B a.a i := by
  obtain ⟨_,_,c,rfl,base,tr,_⟩ := h
  obtain ⟨w⟩ := ParityInvariantCarry.next tr base
  exact ParityInvariantPrice.copied c (Proposal.deterministic c w).updated i m

variable [LT P] [Std.LawfulOrderLT P]
  (h : ParityEncounter.Pending u sc t z) (d : ¬ParityRaw.common u z)
include h

theorem sourceRoot {p : ParityExplore.Panel F (Lex P)} (a : ParityRaw.Arrays u z.forest p)
    (plus : p.g.role y = .plus) (m : x ∈ ends (lines u))
    (src : single t.B (pair (x/2)) = true)
    (inArm : x ∈ ParitySenderTrack.run p.atlas y) :
    x = (track p.units y).1 ∧ root p.units y = x/2 := by
  have bx : p.g.block x = x/2 := by rw [a.groups,ParityGrowthWide.outside u x m]
  have above : p.units.prev (p.g.block x) = none := by
    rw [a.prior,bx]
    cases q : z.forest.parent (x/2) with
    | none => rfl
    | some v =>
      have no := (h.2.2.2.law.ok _ _ q).2.1
      exact False.elim (Bool.false_ne_true (no.symm.trans src))
  obtain ⟨down,w⟩ := generated p.units plus
  have same := ParitySenderTrack.single (home p.atlas w (.stop down) inArm) (.stop above)
  refine ⟨?_,same.trans bx⟩
  rcases List.mem_append.mp inArm with head|tail
  · rw [a.exit] at head
    exact List.mem_singleton.mp head
  have lt := deeper p.atlas w tail
  rw [same] at lt
  exact False.elim (Nat.lt_irrefl _ lt)

include d

theorem firstPath :
    AP1 t.B (ParityRaw.route u z) (lines u) ∧
    ∀ e ∈ lines u, single t.B e = true →
      e.1 ∈ ParityRaw.route u z → e.2 ∈ ParityRaw.route u z → False := by
  let p := ParityGrowthLift.panel u sc h.1 h.2.2.2
  have v := ParityGrowthLift.valid u sc h.1 h.2.2.2
  have m := ParityGrowthLift.meet u sc h.1 h.2.2.2
  have a : ParityRaw.Arrays u z.forest p := ParityEncounter.arrays u sc h.1 h.2.2.2
  obtain ⟨⟨_,sx,sy⟩,_,_⟩ := ParitySenderScan.found _ _ (ParityExplore.dis v) m
  have other : root p.units z.x ≠ root p.units z.y := by
    rw [ParityRaw.rooted a,ParityRaw.rooted a]
    exact d
  rw [←ParityRaw.exact_route a]
  refine ⟨ParitySenderReal.ap1 sx sy other v.real,?_⟩
  intro e mem src l r
  obtain ⟨n,rfl⟩ := SinglePortLines.numbered u _ mem
  have x0 : (pair n).1 ∈ ends (lines u) := ParityTight.ends_iff.mpr ⟨_,mem,.inl rfl⟩
  have y0 : (pair n).2 ∈ ends (lines u) := ParityTight.ends_iff.mpr ⟨_,mem,.inr rfl⟩
  have q : (pair n).1 / 2 = n := by simp [pair]
  have f : (pair n).2 / 2 = n := by simp [pair] <;> omega
  have sourceX : single t.B (pair ((pair n).1/2)) = true := q.symm ▸ src
  have sourceY : single t.B (pair ((pair n).2/2)) = true := f.symm ▸ src
  have ne : (pair n).1 ≠ (pair n).2 := by simp [pair]
  rcases List.mem_append.mp l with l|l <;> rcases List.mem_append.mp r with r|r
  · exact ne ((sourceRoot h a sx x0 sourceX l).1.trans (sourceRoot h a sx y0 sourceY r).1.symm)
  · exact other (((sourceRoot h a sx x0 sourceX l).2.trans q).trans
      ((sourceRoot h a sy y0 sourceY r).2.trans f).symm)
  · exact other (((sourceRoot h a sx y0 sourceY r).2.trans f).trans
      ((sourceRoot h a sy x0 sourceX l).2.trans q).symm)
  exact ne ((sourceRoot h a sy x0 sourceX l).1.trans (sourceRoot h a sy y0 sourceY r).1.symm)

omit d in
theorem toggle (x : Nat) (m : x ∈ ends (lines u)) :
    decide (x ∈ (firstBoard u t z).B') =
      (decide (x ∈ t.B) ^^ decide (x ∈ ParityRaw.route u z)) := by
  have part := h.1.part.mem_iff.mp m
  have nd := (List.nodup_append.mp (h.1.part.nodup_iff.mp (ParityPad.nd u))).2.2
  change decide (x ∈ ParityBare.swap t.B t.N (ParityRaw.route u z)) = _
  rcases List.mem_append.mp part with a|a
  · have b : x ∉ t.N := fun t => nd x a x t rfl
    simp [ParityBare.swap,ParityBare.take,ParityBare.stay,a,b]
  have b : x ∉ t.B := fun t => nd x t x a rfl
  simp [ParityBare.swap,ParityBare.take,ParityBare.stay,a,b]

theorem prior (m : e ∈ lines u) (src : single (firstBoard u t z).B' e = true) :
    single t.B e = true ∧ e.1 ∉ ParityRaw.route u z ∧ e.2 ∉ ParityRaw.route u z := by
  have x0 : e.1 ∈ ends (lines u) := ParityTight.ends_iff.mpr ⟨_,m,.inl rfl⟩
  have y0 : e.2 ∈ ends (lines u) := ParityTight.ends_iff.mpr ⟨_,m,.inr rfl⟩
  unfold ParityDefect.single at src
  rw [toggle h _ x0,toggle h _ y0] at src
  have path := firstPath h d
  have ap := SinglePortLines.notSplit path.1 m
  have off := path.2 _ m
  unfold ParityDefect.single at ap off ⊢
  by_cases a : e.1 ∈ t.B <;> by_cases b : e.2 ∈ t.B <;>
    by_cases p : e.1 ∈ ParityRaw.route u z <;> by_cases q : e.2 ∈ ParityRaw.route u z <;>
    simp [a,b,p,q] at src ap off ⊢

#print axioms priceEq
#print axioms sourceRoot
#print axioms firstPath
#print axioms toggle
#print axioms prior

end BoardUntouched
