import Packet

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! On a refreshed immediate panel, the root contributes a real
singleton. Each subsequent block contributes either two real entries
or both fresh names together with the two ends of the original line.
The conclusion uses only the fields of the actual ticket. -/
namespace QuadTicket
open Lean.Grind ParityCode ParityBud ParityGuard ParityCollision ParityExplore
  ParitySenderTrack ParitySenderPair ImmReady

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P]
  [DecidableEq P] [DecidableLE P] [LT P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P] {u : Input F P} {sc : Scalars P}
  (k : Packet.Ticket u sc)

theorem axes (i : Nat) : i ∈ axis k.p ↔ i ∈ ends (lines u) ∨ i = D u ∨ i = T u := by
  rw [k.hit.valid.part.mem_iff,axis,X,Y,k.hit.rowSlot,k.hit.colSlot,
    k.hit.pending.1,k.hit.pending.2]
  simp only [List.mem_append,List.mem_singleton,List.not_mem_nil,ImmBuild.row,ImmBuild.col]
  split <;> grind

def ClosedNames (xs : List Nat) : Prop :=
  (D u ∈ xs ↔ T u ∈ xs) ∧ xs ⊆ axis k.p

theorem join {xs ys : List Nat} (a : ClosedNames k xs) (b : ClosedNames k ys) :
    ClosedNames k (xs ++ ys) := by
  refine ⟨by simp only [List.mem_append,a.1,b.1],?_⟩
  intro i hi
  exact (List.mem_append.mp hi).elim (fun m => a.2 m) (fun m => b.2 m)

theorem singleton {i : Nat} (hi : i ∈ ends (lines u)) : ClosedNames k [i] := by
  have n : D u ≠ i := fun e => fresh u i (.inr e.symm) hi
  have m : T u ≠ i := fun e => fresh u i (.inl e.symm) hi
  refine ⟨by simp [n,m],?_⟩
  intro j hj
  rw [List.mem_singleton.mp hj]
  exact (axes k i).mpr (.inl hi)

theorem sender {i : Nat} (s : k.p.g.role i = .plus) :
    (ParityGrowth.frame u k.t.B k.z.h k.z.forest).role i = .plus := by
  rw [k.hit.coords] at s
  exact (ImmFrame.sender u k.t k.z (ImmData.gate k.z) (ImmData.child k.z)
    (k.t.B++[ImmBuild.row u k.t (ImmData.parent k.z)]) i).mp s

theorem block {i : Nat} (s : k.p.g.role i = .plus) : k.p.g.block i = i/2 := by
  rw [k.hit.coords]
  exact ImmFrame.names u k.t k.z (ImmData.gate k.z) (ImmData.child k.z)
    (k.t.B++[ImmBuild.row u k.t (ImmData.parent k.z)]) i
    (ParityGrowth.live u _ _ _ _ (sender k s))

theorem first {i : Nat} (s : k.p.g.role i = .plus)
    (p : k.p.units.prev (k.p.g.block i) = none) : ClosedNames k (k.p.atlas.J i) := by
  have d := ImmData.actual u sc k.h.1 k.h.2.2.2 k.m
  rw [k.hit.prev,block k s] at p
  have ne : i ≠ ImmData.child k.z := by
    intro h
    rw [h,← d.together,d.parent] at p
    contradiction
  rw [k.hit.outlet,ImmAtlas.output,if_neg ne]
  exact singleton k (ParityGrowth.live u _ _ _ _ (sender k s))

theorem step {i r : Nat} (s : k.p.g.role i = .plus)
    (p : k.p.units.prev (k.p.g.block i) = some r) :
    ClosedNames k (k.p.atlas.I i ++ k.p.atlas.J i) := by
  have d := ImmData.actual u sc k.h.1 k.h.2.2.2 k.m
  rw [k.hit.inlet,k.hit.outlet,ImmAtlas.input,ImmAtlas.output]
  by_cases e : i = ImmData.child k.z
  · rw [if_pos e,if_pos (show i/2 = ImmData.gate k.z / 2 by rw [e,d.together])]
    refine ⟨by simp,?_⟩
    intro j hj
    apply (axes k j).mpr
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
    · exact .inl d.memG
    · exact .inl d.memA
  have ng : i ≠ ImmData.gate k.z := by
    intro eq
    have ps := sender k s
    rw [eq,d.sg] at ps
    contradiction
  have diff : i/2 ≠ ImmData.gate k.z / 2 := by
    have := d.together
    have := d.ga
    omega
  rw [if_neg diff,if_neg e]
  rw [k.hit.prev,block k s] at p
  obtain ⟨hk,_,eq,_⟩ := k.h.2.2.2.law.ok _ _ p
  exact join k (singleton k ((ParityGrowth.live_iff u _).mpr (eq.symm ▸ hk)))
    (singleton k (ParityGrowth.live u _ _ _ _ (sender k s)))

theorem later {v x : Nat} {xs : List Nat} (h : Way k.p.units v xs x) :
    ClosedNames k (tail k.p.atlas xs) := by
  induction h with
  | last => simp [ClosedNames,tail]
  | next s p _ ih => exact join k (step k s p) ih

theorem whole {i : Nat} (s : k.p.g.role i = .plus) :
    ClosedNames k (ParitySenderTrack.run k.p.atlas i) := by
  obtain ⟨p,h⟩ := generated k.p.units s
  exact join k (first k (start h) p) (later k h)

theorem paired {i j : Nat} (f : meet k.p = some (i,j)) :
    (D u ∈ path k.p.atlas i j ↔ T u ∈ path k.p.atlas i j) ∧
    path k.p.atlas i j ⊆ axis k.p := by
  obtain ⟨⟨_,si,sj⟩,_,_⟩ := ParitySenderScan.found _ _ (dis k.hit.valid) f
  exact join k (whole k si) (whole k sj)

#print axioms axes
#print axioms join
#print axioms singleton
#print axioms sender
#print axioms block
#print axioms first
#print axioms step
#print axioms later
#print axioms whole
#print axioms paired
end QuadTicket
