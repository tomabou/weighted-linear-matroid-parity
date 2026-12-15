import RebuildLive

/-! Exact integer first variation on an arbitrary ordered price group.
No continuity, division, or infinitesimal representation is required. -/
namespace RebuildTangent
open Lean.Grind ParityBud ParityOptimal ParityShieldTerm ParityProgressShape
  ParityConnectGate RebuildGeometry RebuildMove RebuildPrices RebuildLive

variable {P F : Type} [IntModule P] [LE P] [LT P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P] [Field F]

omit [OrderedAdd P] in
theorem floorTangent {S : Nat → Nat → Bool} {q : Nat → P} {d : Nat → Int}
    {cs vs : List Nat} {es : List (Nat × Nat)} (perm : (ends es).Perm vs)
    (nn : ∀ k ∈ cs, 0 ≤ q k) (edge : ∀ k ∈ cs, q k = 0 → 0 ≤ d k)
    (few : ∀ k ∈ cs, 0 < q k → crosses (S k) es ≤ 1) :
    floorCost S d cs vs ≤ ParityBud.cost (sep S d cs) es := by
  induction cs with
  | nil => rw [cost_nil,floorCost]; omega
  | cons k cs ih =>
    have t := ih (fun _ h => nn _ (List.mem_cons_of_mem _ h))
      (fun _ h => edge _ (List.mem_cons_of_mem _ h))
      (fun _ h => few _ (List.mem_cons_of_mem _ h))
    rw [floorCost,cost_cons]
    apply OrderedAdd.add_le_add _ t
    have p := crossing_parity (S k) es
    rw [pop_perm _ perm] at p
    by_cases e : q k = 0
    · exact (ParityTight.compare_one (edge _ List.mem_cons_self e) (by omega)
        (fun _ => by omega)).1
    have z := nn k List.mem_cons_self
    have le := few k List.mem_cons_self (by grind)
    rw [show pop (S k) vs % 2 = crosses (S k) es by omega]; omega

variable {s : State F P} {H v : Nat} {X Y : List Nat}

theorem tangent (valid : Feasible s.w s.cs s.M s.p) (f : Live s H v X Y)
    (d : Prices Int) (edge : ∀ k ∈ s.cs, s.p.q k = 0 → 0 ≤ d.q k)
    (tight : ∀ i j, s.M i j ≠ 0 → s.w.S H i = true → s.w.S H j = true →
      sep s.w.S s.p.q s.cs i j = s.p.a i + s.p.a j →
      sep s.w.S d.q s.cs i j ≤ d.a i + d.a j) :
    0 ≤ RebuildMove.cost s.w s.cs (X++Y) d := by
  obtain ⟨es,perm,orient,nz⟩ := ParityShieldDet.choose f.1.det
  have bal : price s.p.a (X++Y) = floorCost s.w.S s.p.q s.cs (X++Y) := by
    have h := f.1.gap
    unfold RebuildMove.cost gap at h
    grind
  obtain ⟨bound,few⟩ := ParityShieldTerm.saturated valid.nonneg bal perm
    (fun e he => valid.dual _ _ (nz e he))
  have left := floorTangent perm valid.nonneg edge few
  have right : ParityBud.cost (sep s.w.S d.q s.cs) es ≤ price d.a (ends es) := by
    apply cost_dual
    intro e he
    obtain ⟨x,y⟩ := orient e he
    apply tight _ _ (nz e he) _ _ (bound e he)
    · exact f.1.foot.inside _ (List.mem_cons_of_mem _ (List.mem_append_left _ x))
    · exact f.1.foot.inside _ (List.mem_cons_of_mem _ (List.mem_append_right _ y))
  rw [price_perm _ perm] at right
  unfold RebuildMove.cost gap
  omega

#print axioms floorTangent
#print axioms tangent
end RebuildTangent
