import ParityCollision
import ParityProgressStep

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Two complementary queries at a fixed forest. A second index on
sender heights detects edges to idle points in either orientation.
Both lists are generated before reading the field entries. -/
namespace ParityExplore
open Lean.Grind ParityGuard ParityUnits ParitySenderTrack ParitySenderPair ParitySenderReal
  ParitySenderCuts ParitySenderScan ParityBud ParityLayout ParityBridge ParityPad
  ParityCollision ParityCode
variable {F P Q : Type} [Field F] [IntModule Q] [LE Q] [LT Q]

structure Panel (F Q : Type) [Field F] [IntModule Q] [LE Q] [LT Q] where
  B : List Nat
  N : List Nat
  D : List Nat
  E : List Nat
  U : List Nat
  W : List Nat
  M : Nat → Nat → F
  K : Nat → Nat → F
  g : Frame Nat Nat Q
  units : Units g Nat
  graph : ParityBR.Graph Nat
  atlas : Atlas units graph
  dual : ParityTight.Dual graph (ParityNonzero.edge M (B++(D++U)) (N++(E++W))) Nat Q
  pts : List Nat

variable (p : Panel F Q)
def X := p.B++(p.D++p.U)
def Y := p.N++(p.E++p.W)
def axis := X p ++ Y p

structure Valid (u : Input F P) (p : Panel F Q) : Prop where
  part : (ends (lines u)).Perm (p.B++p.N)
  nd : (axis p).Nodup
  support : ∀ i j, p.M i j ≠ 0 → i ∈ X p ∧ j ∈ Y p
  live : ∀ i, p.g.role i = .plus → i ∈ p.pts
  initial : p.g.h = ParityProgressWitness.height p.dual.S p.dual.cs p.dual.h p.dual.q
  confined : ∀ k ∈ p.dual.cs, ∀ i j, p.dual.S k i = true → p.dual.S k j = true →
    p.g.block i = p.g.block j
  loc : Local p.atlas
  marks : Marks p.atlas
  real : Real p.atlas p.B (lines u)
  rep : Represents (matrix u) u.rows p.B p.N (p.D++p.U) (p.E++p.W) p.M p.K

variable {p} {u : Input F P} (v : Valid u p) {i j : Nat}
include v in
theorem dis : ∀ i ∈ X p, i ∉ Y p := by
  intro i hi hj
  exact (List.nodup_append.mp v.nd).2.2 _ hi _ hj rfl

variable [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q]

include v in
theorem tight (out : Outside p.g i j) (nz : p.M i j ≠ 0) (eq : p.g.h i + p.g.h j = 0) :
    p.graph.edge i j := by
  obtain ⟨hi,hj⟩ := v.support _ _ nz
  refine (p.dual.edge _ _).mpr ⟨.inl ⟨hi,hj,nz⟩,?_⟩
  rw [ParityProgressNext.separate (fun k hk h => Bool.eq_false_iff.mpr
    (fun e => out (v.confined k hk i j h e)))]
  rw [v.initial] at eq
  unfold ParityProgressWitness.height at eq
  grind

variable (p) [DecidableEq Q] [DecidableEq F]

/-- The idle endpoint determines a unique sender key. -/
def request (j : Nat) : Option (Nat × Nat) := do
  if p.g.role j ≠ .idle then return ← none
  let i ← (byList p.g [] p.pts).sender (-p.g.h j)
  if p.g.block i = p.g.block j then return ← none
  return (i,j)

def pending := (axis p).filterMap (request p)
def discover := (pending p).find? (check p.dual)
def meet := ParitySenderScan.find p.atlas p.dual p.pts

omit [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q] [DecidableEq F] in
theorem linear : (pending p).length + (queries p.atlas p.pts).length ≤
    (axis p).length + p.pts.length :=
  Nat.add_le_add (List.length_filterMap_le _ _) (ParitySenderScan.linear _ _)

variable {p}

omit [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q] in
include v in
theorem discovered (hit : discover p = some (i,j)) :
    Outside p.g i j ∧ p.g.role i = .plus ∧ p.g.role j = .idle ∧ p.graph.edge i j := by
  have e := (test p.dual (dis v)).mp (List.find?_some hit)
  obtain ⟨z,_,b⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some hit)
  by_cases idle : p.g.role z = .idle
  · cases a : (byList p.g [] p.pts).sender (-p.g.h z) with
    | none => simp [request,idle,a] at b
    | some r =>
      have tmp := List.find?_some (show p.pts.find? (fun x => decide (p.g.role x = Role.plus ∧ p.g.h x = -p.g.h z)) = some r from a)
      simp only [decide_eq_true_eq] at tmp
      have sr := tmp.1
      by_cases same : p.g.block r = p.g.block z
      · simp [request,idle,a,same] at b
      · simp [request,idle,a,same] at b
        obtain ⟨rfl,rfl⟩ := b
        exact ⟨same,sr,idle,e⟩
  · simp [request,idle] at b

include v in
theorem available (out : Outside p.g i j) (s : p.g.role i = .plus)
    (idle : p.g.role j = .idle) (m : j ∈ axis p) (eq : p.g.h i + p.g.h j = 0)
    (e : p.graph.edge i j) : discover p ≠ none := by
  have hv : -p.g.h j = p.g.h i := by grind
  have got := (covered (unique_from_paths (ParityForest.paths (forest p.units))) []
    p.pts (by simp)).2 i (v.live i s) s
  have a : request p j = some (i,j) := by
    unfold Outside at out
    simp [request,idle,hv,got,out]
  intro no
  exact List.find?_eq_none.mp no _ (List.mem_filterMap.mpr ⟨j,m,a⟩)
    ((test p.dual (dis v)).mpr e)

include v in
theorem closed (none₁ : meet p = none) (none₂ : discover p = none) : Closed p.g p.M := by
  intro i j out conv eq
  apply Classical.byContradiction
  intro nz
  have e := tight v out nz eq
  obtain ⟨hi,hj⟩ := v.support _ _ nz
  rcases conv with s|s|s
  · exact (missed p.atlas p.dual (dis v) v.live).mp none₁ i j ⟨out,s⟩ e
  · exact available v out s.1 s.2 (List.mem_append_right _ hj) eq e none₂
  · exact available v (Ne.symm out) s.2 s.1 (List.mem_append_left _ hi)
      (by grind) (p.atlas.rev i j e) none₂

#print axioms dis
#print axioms tight
#print axioms linear
#print axioms discovered
#print axioms available
#print axioms closed
end ParityExplore
