import BoardOpenOne
/-!
Dual and side feasibility at every masked retirement, with either
orientation of the pivot and no entry oracle. The two pivot endpoints
have zero cut-depth after the payment. This makes the heights of their
neighbors bound the two sides of every new exterior entry separately.
-/
namespace BoardCalendar.Break
open Lean.Grind ParityCode ParityGuard ParityPrice ForestLine.Executable
  ParityBud RebuildGeometry RebuildLive RebuildBorderShape RebuildRetire
  RebuildBorder RebuildRep RebuildSupport
open ForestLine (Touch)
open RebuildMove (bud tip)
open ParityShieldPort (depth)
variable {F P : Type} [Field F] [IntModule P] {s : Log F P}
  {b : RebuildLive.State F (Lex P)} {i j k x g r e p y z : Nat} {m : k ∈ b.w.keys}
  {δ : Lex P} [LE P] {sc : Scalars P}
  (a : Break s b k r g m sc δ)
include a

theorem sparse : (openOne s b k m e p δ).shelf.Sparse := by
  refine ⟨a.axes.nodup_iff.mpr (retired b k m).w.labels,?_⟩
  have ax : Axis b s.desk.shelf.B s.desk.shelf.N := by
    intro i j nz
    rw [←a.chart.matrix] at nz
    obtain ⟨l,h⟩ := a.old.sparse.2 i j nz
    exact ⟨(a.chart.dummies.append_left s.desk.shelf.B).mem_iff.mp l,
      (a.chart.extras.append_left s.desk.shelf.N).mem_iff.mp h⟩
  exact dropAxis ax m

theorem axisTouch (hit : Touch (retired b k m).M i j) :
    i ∈ (retired b k m).w.panel ∧ j ∈ (retired b k m).w.panel := by
  have sp := a.sparse (e:=g) (p:=r)
  have perm := a.axes (e:=g) (p:=r)
  rcases hit with h|h
  · obtain ⟨l,q⟩ := sp.2 i j h
    exact ⟨perm.mem_iff.mp (List.mem_append_left _ l),perm.mem_iff.mp (List.mem_append_right _ q)⟩
  obtain ⟨l,q⟩ := sp.2 j i h
  exact ⟨perm.mem_iff.mp (List.mem_append_right _ q),perm.mem_iff.mp (List.mem_append_left _ l)⟩

theorem addition (hit : Touch (retired b k m).M i j) (abs : ¬Touch b.M i j) :
    (Touch b.M i (bud b.w k) ∧ Touch b.M (tip b.w k) j) ∨
    (Touch b.M j (bud b.w k) ∧ Touch b.M (tip b.w k) i) := by
  obtain ⟨hi,hj⟩ := a.axisTouch hit
  unfold bud tip
  rcases hit with f|f
  · have q := a.br.sch i hi j hj
    have ne : schur b.M (R b k) (C b k) i j ≠ b.M i j := fun h =>
      abs (.inl (fun z => f (q.symm.trans (h.trans z))))
    obtain ⟨l,u⟩ := RebuildGraftDual.changed ne
    split
    · exact .inl ⟨.inl l,.inl u⟩
    exact .inr ⟨.inr u,.inr l⟩
  have q := a.br.sch j hj i hi
  have ne : schur b.M (R b k) (C b k) j i ≠ b.M j i := fun h =>
    abs (.inr (fun z => f (q.symm.trans (h.trans z))))
  obtain ⟨l,u⟩ := RebuildGraftDual.changed ne
  split
  · exact .inr ⟨.inl l,.inl u⟩
  exact .inl ⟨.inr u,.inr l⟩

theorem byBud (out : s.desk.s.g.block i ≠ s.desk.s.g.block (bud b.w k))
    (hit : Touch (retired b k m).M i j) (abs : ¬Touch b.M i j) :
    Touch b.M i (bud b.w k) ∧ Touch b.M (tip b.w k) j :=
  (a.addition hit abs).resolve_right (fun y => a.noTip out y.2.symm)

theorem topTip (l : Nat) (hl : l ∈ b.cs) (tr : b.w.S l (tip b.w k) = true) :
    b.p.q l = 0 := by
  by_cases same : l = k
  · subst l; exact a.br.zero
  have rest : l ∈ (retired b k m).cs := b.nd.mem_erase_iff.mpr ⟨same,hl⟩
  have apart := a.br.apart _ rest
  change b.w.S l (b.w.t k).1 = b.w.S l (b.w.t k).2 at apart
  have out := a.neg.top l hl
  unfold tip at tr
  unfold bud at out
  split at tr <;> split at out <;> grind only

variable [Std.IsLinearOrder P] [OrderedAdd P]

theorem tipLower (arc : Touch b.M (tip b.w k) i) :
    BoardHeight.h b (bud b.w k) ≤ BoardHeight.h b i := by
  have cap := df a.valid arc
  have cost : sep b.w.S b.p.q b.cs (tip b.w k) i = depth b.w.S b.p.q b.cs i := by
    suffices ∀ cs, cs ⊆ b.cs →
        sep b.w.S b.p.q cs (tip b.w k) i = depth b.w.S b.p.q cs i from this _ (fun _ h => h)
    intro cs
    induction cs with
    | nil => intro; rfl
    | cons l ls ih =>
      intro sub
      rw [sep,depth,ih (fun _ h => sub (List.mem_cons_of_mem _ h))]
      cases tr : b.w.S l (tip b.w k) with
      | false => cases b.w.S l i <;> simp
      | true => rw [a.topTip l (sub List.mem_cons_self) tr]; split <;> split <;> rfl
  have pair : b.p.a (tip b.w k) + b.p.a (bud b.w k) = 0 := by
    have p := a.br.pair
    change b.p.a (b.w.t k).1 + b.p.a (b.w.t k).2 = 0 at p
    unfold tip bud
    split <;> grind only
  rw [cost] at cap
  unfold BoardHeight.h ParityProgressWitness.height
  rw [depthZero a.neg.top]
  grind only

theorem budLower (arc : Touch b.M i (bud b.w k)) :
    0 ≤ BoardHeight.h b i + BoardHeight.h b (bud b.w k) := by
  have cap := df a.valid arc.symm
  have sub : ∀ l ∈ b.cs, b.w.S l (bud b.w k) = true → b.w.S l i = true := by
    intro l hl e; rw [a.neg.top _ hl] at e; contradiction
  rw [ParityShieldPort.diff sub,depthZero a.neg.top] at cap
  unfold BoardHeight.h ParityProgressWitness.height
  rw [depthZero a.neg.top]
  grind only

theorem exteriorPrice (out : Outside s.desk.s.g i j)
    (arc : Touch (retired b k m).M i j) :
    0 ≤ (s.desk.bump δ).s.g.h i + (s.desk.bump δ).s.g.h j := by
  by_cases old : Touch b.M i j
  · rw [←a.chart.matrix] at old
    exact a.current.across out old
  obtain ⟨l,r⟩ := a.axisTouch arc
  rw [a.map (insidePanel a.br.toExt l),a.map (insidePanel a.br.toExt r)]
  rcases a.addition arc old with ⟨p,t⟩|⟨p,t⟩ <;>
    have u := a.tipLower t <;> have w := a.budLower p <;> grind only

theorem feasible : Feasible (openOne s b k m e p δ).s.g (retired b k m).M :=
  fun _ _ out nz => a.exteriorPrice out (.inl nz)

#print axioms sparse
#print axioms addition
#print axioms tipLower
#print axioms feasible
end BoardCalendar.Break
