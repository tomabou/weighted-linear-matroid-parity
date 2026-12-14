import ForestAnchor

/-!
The first search never creates a tight edge between residual
nonsenders on distinct lines. Indeed such endpoints were never plus,
their heights could only increase, and every initially nonzero
entry between different lines was strictly slack. This is a property
of the executable input-driven search, not an assumption on the
collision certificate.
-/
namespace ForestPassive
open Lean.Grind ParityCode ParityPrice ParityGuard ParityGrowth ParityGrowthRun
  ParityPricePlain ParityCollision ParityBud ParityPriceOffset ParityProgressNext
  ParityGrowthWave ParitySenderScan ParitySenderTrack ParityGrowthPhase
  ParityGrowthSolve ForestLine
variable {F P : Type} {u : Input F P}
  [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  {s r : State} {h : Nat → Lex P} {τ δ : Lex P}

def Gap (u : Input F P) (t : ParityInit.Table Nat F) (h : Nat → Lex P) (s : State) :=
  ∀ i j, (frame u t.B h s).role i ≠ .plus → (frame u t.B h s).role j ≠ .plus →
    i/2 ≠ j/2 → Touch t.M i j → 0 < h i + h j

omit [DecidableEq P] [DecidableLE P] [LT P] [Std.LawfulOrderLT P] in
theorem nonnegative (df : DF u t h τ) {i j : Nat} (ne : i/2 ≠ j/2)
    (nz : t.M i j ≠ 0) : 0 ≤ h i + h j := by
  have a := df i j nz
  rw [ParityProgressNext.separate (by
    intro k _ x
    simp [ParityPriceMotion.S] at x ⊢
    exact fun f => ne (x.trans f.symm)),physical,physical] at a
  grind

theorem startGap (v : ParityPriceEvent.Valid u sc t) :
    Gap u t (ParityGrowthEvent.base u sc t.B).h ParityGrowth.start := by
  let f := (ParityGrowthEvent.base u sc t.B).h
  have strict (i j : Nat) (ne : i/2 ≠ j/2) (nz : t.M i j ≠ 0) : 0 < f i + f j := by
    have h : 0 ≤ f i + f j := nonnegative (opening u sc v).df ne nz
    obtain ⟨a,b,_⟩ := ParityPriceEvent.split u sc v _ _ nz
    have h' : f i + f j ≠ 0 := fun e => ne (ParityPriceDigits.separate u sc a b e)
    grind
  rintro i j _ _ ne (nz|nz)
  · exact strict _ _ ne nz
  rw [AddCommMonoid.add_comm]
  exact strict _ _ (Ne.symm ne) nz

omit [DecidableLE P] [DecidableEq F] [DecidableEq P] [LT P] [Std.LawfulOrderLT P] in
theorem movedGap (g : Gap u t h s) (p : 0 < δ) : Gap u t (moved u t h s δ) s := by
  have inc (i : Nat) (n : (frame u t.B h s).role i ≠ .plus) :
      h i ≤ moved u t h s δ i := by
    change h i ≤ move ((frame u t.B h s).role i) (h i) δ
    cases e : (frame u t.B h s).role i <;> rw [move] <;> grind
  intro i j ni nj ne nz
  have := g _ _ ni nj ne nz
  have := inc i ni
  have := inc j nj
  grind

omit [DecidableLE P] [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P] in
theorem afterScan {G : ParityBR.Graph Nat}
    {d : ParityTight.Dual G (ParityNonzero.edge t.M t.B t.N) Nat (Lex P)}
    {c : Chart u t.B h G} (tr : Trace d c s r) (g : Gap u t h s) : Gap u t h r := by
  induction tr with
  | endAt => exact g
  | reveal _ _ found _ ih =>
    have ft := ParityGrowthRun.valid c (List.mem_of_find?_eq_some found)
    exact ih (fun i j ni nj => g i j
      (fun hi => ni (stable ft hi)) (fun hj => nj (stable ft hj)))

variable (u : Input F P) (sc : Scalars P)
theorem carryGap (even : u.m % 2 = 0) (pos : 0 < ParityDefect.defect t.B (lines u))
    (v : ParityPriceEvent.Valid u sc t) (w : Stable u sc t h τ s)
    (g : Gap u t h s) (n : Nat) (room : (vacant u s).length < n) :
    ∃ z, drive u sc t n h τ s = some z ∧ Gap u t z.h z.forest := by
  induction n generalizing s h τ with
  | zero => omega
  | succ n ih =>
    obtain ⟨δ,hd,first,df,law,openNow⟩ :=
      ParityPricePlain.advance u sc even pos v w.nn w.df w.law w.cls
    let z := moved u t h s δ
    let r := ParityPriceScan.grow u t z (τ+δ) (ids u).length s
    have nn : 0 ≤ τ+δ := by have := w.nn; grind
    have form := carry u sc w.form w.law δ
    have whole : Exact (tiny sc) z (τ+δ) :=
      ParityGrowthWave.after u _ (refineAll sc w.whole) (elapsed u sc w.whole first)
    have record := ParityPriceClosed.ledger u sc w.law w.ledger w.nn hd df
    have off : ∀ i ∈ t.B, i ∉ t.N :=
      fun _ hi hj => (List.nodup_append.mp (v.part.nodup_iff.mp (ParityPad.nd u))).2.2 _ hi _ hj rfl
    let d := dual u nn df
    let c := book u sc whole form
    have tr : Trace d c s r := by
      unfold r
      rw [ParityPriceScan.agrees u sc whole form law nn df off]
      exact total c law d off _ (List.length_filter_le _ _)
    have gap := afterScan tr (movedGap g hd)
    obtain ⟨b,_⟩ := stop c d tr
    rw [drive,ParityPriceClosed.scanned u sc v first]
    change ∃ result, (match ParityPriceScan.meet u t z (τ+δ) r with
        | none => drive u sc t n z (τ+δ) r
        | some (x,y) => some ⟨z,τ+δ,r,x,y⟩) = some result ∧ _
    cases m : ParityPriceScan.meet u t z (τ+δ) r with
    | some xy =>
      obtain ⟨x,y⟩ := xy
      exact ⟨_,rfl,gap⟩
    | none =>
      rw [ParityPriceScan.meeting u sc whole form b nn df] at m
      have listed (i j) (nz : t.M i j ≠ 0) : i ∈ ends (lines u) ∧ j ∈ ends (lines u) := by
        obtain ⟨hi,hj⟩ := v.panel i j nz
        exact ⟨v.part.symm.subset (List.mem_append_left _ hi),
          v.part.symm.subset (List.mem_append_right _ hj)⟩
      have tight (i j) (ne : i/2 ≠ j/2) (nz : t.M i j ≠ 0) (eq : z i + z j = 0) :
          (graph u t z (τ+δ)).edge i j :=
        (crossing u ne).mpr ⟨.inl ⟨(v.panel i j nz).1,(v.panel i j nz).2,nz⟩,eq⟩
      obtain ⟨cls,lt,no⟩ := ParityGrowthPhase.change c off tr listed tight openNow m
      have next : Stable u sc t z (τ+δ) r :=
        ⟨nn,df,b,cls,form,ParityGrowthWave.after u sc w.whole
          (wholeIf u sc w.whole v.panel first no),record⟩
      exact ih next gap (by omega)


theorem computedGap (even : u.m % 2 = 0) (pos : 0 < ParityDefect.defect t.B (lines u))
    (v : ParityPriceEvent.Valid u sc t) (found : ParityGrowthSolve.run u sc t = some z) :
    Gap u t z.h z.forest := by
  obtain ⟨z',e,strict⟩ := carryGap u sc even pos v (opening u sc v) (startGap v)
    _ (Nat.lt_succ_of_le (List.length_filter_le _ _))
  rw [ParityGrowthSolve.run,e] at found
  cases found; exact strict

theorem actualGap (enc : ParityEncounter.run u sc = .merge t z) : Gap u t z.h z.forest := by
  have answer := ParityEncounter.progress u sc
  rw [enc] at answer
  have v := answer.1.1
  have even := mergeEven enc
  rw [ParityEncounter.run] at enc
  split at enc
  · contradiction
  split at enc
  · contradiction
  split at enc
  · contradiction
  rename_i n
  split at enc
  · contradiction
  rename_i d got
  split at enc
  · cases enc
    exact computedGap u sc even (Nat.pos_of_ne_zero n) v got
  split at enc <;> contradiction

#print axioms nonnegative
#print axioms startGap
#print axioms movedGap
#print axioms afterScan
#print axioms carryGap
#print axioms computedGap
#print axioms actualGap
end ForestPassive
