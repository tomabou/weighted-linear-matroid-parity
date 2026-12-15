import BoardTipWitness
/-!
If the retiring pivot cancels the old parent-to-entry edge, a
simultaneous parent-to-bud contact and an entry-to-tip contact are both
forced. DF2 then identifies the old entry with the bud in price. Along
a BR4 arm the other endpoint has exactly that price too, but it cannot
have had its own parent edge: the two exposed gate tags would agree.
This argument does not assume that the two events have different dates.
-/
namespace BoardCalendar
open Lean.Grind ParityCode ParityGuard ParityPrice ForestLine.Executable
  ParityBud RebuildGeometry RebuildLive RebuildBorderShape RebuildRetire
  RebuildBorder RebuildGraftDual ParityShieldTerm
open ForestLine (Touch)
open RebuildMove (bud tip)
open ParityShieldPort (depth)
variable {F P : Type} [Field F] [IntModule P] {s : Log F P}
  {b : RebuildLive.State F (Lex P)} {i j l k x g r d : Nat} {m : k ∈ b.w.keys}
  {δ : Lex P}

theorem altered (br : Border (retired b k m) b k)
    (hr : r ∈ (retired b k m).w.panel) (hg : g ∈ (retired b k m).w.panel)
    (old : Touch b.M r g) (gone : ¬Touch (retired b k m).M r g)
    (closed : ¬Touch b.M r (tip b.w k)) :
    Touch b.M r (bud b.w k) ∧ Touch b.M (tip b.w k) g := by
  unfold bud tip
  unfold tip at closed
  rcases old with old|old
  · have diff : schur b.M (R b k) (C b k) r g ≠ b.M r g := by
      rw [show schur b.M (R b k) (C b k) r g = _ from br.sch r hr g hg]
      exact fun h => gone (.inl (fun z => old (h.symm.trans z)))
    obtain ⟨u,v⟩ := RebuildGraftDual.changed diff
    split
    · exact ⟨.inl u,.inl v⟩
    · rw [ite_eq_right ‹_›] at closed
      exact False.elim (closed (.inl u))
  have diff : schur b.M (R b k) (C b k) g r ≠ b.M g r := by
    rw [show schur b.M (R b k) (C b k) g r = _ from br.sch g hg r hr]
    exact fun h => gone (.inr (fun z => old (h.symm.trans z)))
  obtain ⟨u,v⟩ := RebuildGraftDual.changed diff
  split
  · rw [ite_eq_left ‹_›] at closed
    exact False.elim (closed (.inr v))
  · exact ⟨.inr v,.inr u⟩

variable [LE P] [Std.IsLinearOrder P] [OrderedAdd P] {sc : Scalars P}

theorem nodeInject [LT P] [Std.LawfulOrderLT P] {a : Book P} {n : ForestChain.Node Nat a.ls (a.Own (a.g.block d))}
    (back : a.Backward sc (a.g.block d) d n) (live : n.live j)
    (same : a.g.h j = a.g.h (a.entry d)) : j = a.entry d := by
  have left := ParityPriceRead.decode sc (back.price _ live)
  have right := ParityPriceRead.decode sc (back.price _ back.entry)
  rw [same] at left
  have eq := left.symm.trans right
  apply n.sep _ _ live back.entry
  intro i
  by_cases member : i ∈ a.ls
  · exact ParityRoute.same_digit member (n.good _ live).small (n.good _ back.entry).small
      (by rw [eq,Int.sub_self]) (ParityRoute.zero_shift _ _)
  have u : n.tag j i = 0 := Classical.byContradiction
    (fun ne => member ((n.good _ live).used i ne).2.1)
  have v : n.tag (a.entry d) i = 0 := Classical.byContradiction
    (fun ne => member ((n.good _ back.entry).used i ne).2.1)
  exact u.trans v.symm

omit [Std.IsLinearOrder P] [OrderedAdd P] in
theorem df (valid : RebuildPrices.Feasible b.w b.cs b.M b.p) (hit : Touch b.M i j) :
    sep b.w.S b.p.q b.cs i j ≤ b.p.a i + b.p.a j := by
  rcases hit with a|a
  · exact valid.dual i j a
  rw [ParityTight.sep_symm,AddCommMonoid.add_comm]
  exact valid.dual j i a

theorem limit (valid : RebuildPrices.Feasible b.w b.cs b.M b.p)
    (br : Border (retired b k m) b k)
    (top : ∀ l ∈ b.cs, b.w.S l (bud b.w k) = false)
    (inside : b.w.S k g = true)
    (parent : BoardHeight.h b r + BoardHeight.h b g = 0)
    (hitD : Touch b.M r (bud b.w k)) (hitT : Touch b.M (tip b.w k) g) :
    BoardHeight.h b g = BoardHeight.h b (bud b.w k) := by
  have cap := df valid hitD.symm
  have low := df valid hitT
  have arc : ∀ l ∈ b.cs, b.w.S l (tip b.w k) = true → b.w.S l g = true := by
    intro l hl tr
    by_cases same : l = k
    · subst l; exact inside
    have rest : l ∈ (retired b k m).cs := b.nd.mem_erase_iff.mpr ⟨same,hl⟩
    have apart := br.apart _ rest
    change b.w.S l (b.w.t k).1 = b.w.S l (b.w.t k).2 at apart
    have out := top l hl
    unfold tip at tr
    unfold bud at out
    split at tr <;> split at out <;> grind only
  have tip0 : depth b.w.S b.p.q b.cs (tip b.w k) = 0 := by
    apply depthNull
    intro l hl tr
    by_cases same : l = k
    · subst l; exact br.zero
    have rest : l ∈ (retired b k m).cs := b.nd.mem_erase_iff.mpr ⟨same,hl⟩
    have apart := br.apart _ rest
    change b.w.S l (b.w.t k).1 = b.w.S l (b.w.t k).2 at apart
    have out := top l hl
    unfold tip at tr
    unfold bud at out
    split at tr <;> split at out <;> grind only
  have pair : b.p.a (tip b.w k) + b.p.a (bud b.w k) = 0 := by
    have p := br.pair
    change b.p.a (b.w.t k).1 + b.p.a (b.w.t k).2 = 0 at p
    unfold tip bud
    split <;> grind only
  rw [ParityShieldPort.diff arc,tip0] at low
  have sub : ∀ l ∈ b.cs, b.w.S l (bud b.w k) = true → b.w.S l r = true := by
    intro l hl e; rw [top _ hl] at e; contradiction
  rw [ParityShieldPort.diff sub,depthZero top] at cap
  unfold BoardHeight.h ParityProgressWitness.height at parent ⊢
  rw [depthZero top]
  grind only

#print axioms altered
#print axioms nodeInject
#print axioms limit
end BoardCalendar
