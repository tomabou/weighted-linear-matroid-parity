import RebuildPartition

/-! A deterministic local-event selector. Parent exhaustion wins all
ties. The returned optional pair is an actual nonzero matrix entry,
not a noncomputable existential. This is a reference scan, not the
fast support-oracle implementation. -/
namespace RebuildSelect
open Lean.Grind ParityBud ParityCode ParityConnectGate RebuildGeometry RebuildMove
  RebuildPrices RebuildLive RebuildLimbs RebuildVirtual RebuildSlack RebuildForced
  RebuildPartition

abbrev Entry := Nat × Nat

variable {P F : Type} [IntModule P] [LE P] [Field F] [DecidableEq F]

def candidates (s : State F P) (H : Nat) (ks : List Nat) : List Entry :=
  (s.w.panel.flatMap fun i => s.w.panel.map (fun j => (i,j))).filter (fun e =>
    decide (s.M e.1 e.2 ≠ 0) &&
    decide (0 < pop (belongs s.w e.1) ks + (isTip s.w H e.1).toNat) &&
    decide (0 < pop (belongs s.w e.2) ks + (isTip s.w H e.2).toNat) &&
    !(ks.any (fun k => s.w.S k e.1 && s.w.S k e.2)))

def time (sc : Scalars P) (s : State F P) (H : Nat) : Option Entry → P
  | none => s.p.q H
  | some (i,j) => sc.half (slack s.w s.cs s.p i j)

variable {s : State F P} {H i j : Nat} {ks : List Nat} {σ a : Nat → Int}

theorem candidate (valid : Feasible s.w s.cs s.M s.p) :
    (i,j) ∈ candidates s H ks ↔ s.M i j ≠ 0 ∧ critical s.w H ks i j := by
  simp only [candidates,List.mem_filter,List.mem_flatMap,List.mem_map,
    Prod.mk.injEq,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',List.any_eq_false,
    critical,positive,sameChild]
  constructor
  · rintro ⟨_,⟨⟨nz,x⟩,y⟩,t⟩
    exact ⟨nz,x,y,fun ⟨k,h,m,n⟩ => t k h ⟨m,n⟩⟩
  rintro ⟨nz,x,y,t⟩
  obtain ⟨hi,hj⟩ := valid.support _ _ nz
  exact ⟨⟨i,hi,j,hj,rfl,rfl⟩,⟨⟨nz,x⟩,y⟩,fun k h p => t ⟨k,h,p⟩⟩

variable [DecidableLE P]
def select (t : Option Entry → P) : List Entry → Option Entry
  | [] => none
  | e::es =>
    let tail := select t es
    if t tail ≤ t (some e) then tail else some e

def winner (sc : Scalars P) (s : State F P) (H : Nat) (ks : List Nat) : Option Entry :=
  select (time sc s H) (candidates s H ks)

def delta (sc : Scalars P) (s : State F P) (H : Nat) (ks : List Nat) :=
  time sc s H (winner sc s H ks)

def advance (sc : Scalars P) (s : State F P) (H : Nat) (ks : List Nat) :=
  paid s H ks (delta sc s H ks)

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P]

omit [IntModule P] in
theorem selected (t : Option Entry → P) (es : List Entry) :
    t (select t es) ≤ t none ∧
    (∀ e ∈ es, t (select t es) ≤ t (some e)) ∧
    (∀ e, select t es = some e → e ∈ es ∧ t (some e) < t none) := by
  induction es with
  | nil =>
    rw [select]
    exact ⟨by grind,by simp,by simp⟩
  | cons e es ih =>
    obtain ⟨cap,low,whereFrom⟩ := ih
    rw [select]
    split
    · rename_i cmp
      refine ⟨cap,?_,?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl|h
        · exact cmp
        exact low _ h
      intro x hx
      obtain ⟨m,h⟩ := whereFrom _ hx
      exact ⟨List.mem_cons_of_mem _ m,h⟩
    rename_i cmp
    refine ⟨by grind,?_,?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|h
      · grind
      have l := low _ h
      grind
    intro x hx
    cases hx
    exact ⟨List.mem_cons_self,by grind⟩

variable [OrderedAdd P]

theorem safe (sc : Scalars P) (valid : Feasible s.w s.cs s.M s.p) (pos : 0 < s.p.q H)
    (c : Closed s H ks a σ) (f : Full s H) :
    let δ := delta sc s H ks
    0 < δ ∧ Safe s.w s.cs s.M s.p H ks δ ∧
      ∀ e, winner sc s H ks = some e →
        s.M e.1 e.2 ≠ 0 ∧ critical s.w H ks e.1 e.2 ∧ δ < s.p.q H ∧
        δ + δ = slack s.w s.cs s.p e.1 e.2 := by
  dsimp only
  obtain ⟨l,strict⟩ := layerAndStrict valid pos c f
  obtain ⟨cap,low,whereFrom⟩ := selected (time sc s H) (candidates s H ks)
  have hit : ∀ e, winner sc s H ks = some e →
      s.M e.1 e.2 ≠ 0 ∧ critical s.w H ks e.1 e.2 ∧ delta sc s H ks < s.p.q H ∧
      delta sc s H ks + delta sc s H ks = slack s.w s.cs s.p e.1 e.2 := by
    rintro ⟨i,j⟩ h
    obtain ⟨m,p⟩ := whereFrom _ h
    obtain ⟨nz,crit⟩ := (candidate valid).mp m
    rw [delta,h]
    exact ⟨nz,crit,p,sc.halves _⟩
  have p : 0 < delta sc s H ks := by
    cases e : winner sc s H ks with
    | none => rw [delta,e,time]; exact pos
    | some h =>
      obtain ⟨nz,crit,_,eq⟩ := hit h e
      have z := strict _ _ nz crit
      grind
  refine ⟨p,⟨l,by grind,cap,?_⟩,hit⟩
  intro i j nz crit
  have le : delta sc s H ks ≤ sc.half (slack s.w s.cs s.p i j) :=
    low (i,j) ((candidate valid).mpr ⟨nz,crit⟩)
  exact (sc.halves _ : sc.half (slack s.w s.cs s.p i j) + _ = _)
    ▸ OrderedAdd.add_le_add le le

#print axioms candidate
#print axioms selected
#print axioms safe

end RebuildSelect
