import ForestExchange

/-! The historical cut list after extension is a genuine trace of
real-line unions. Any source cut is witnessed by its original split
line. A normal block either keeps its existing gate, or the actual
retiring coordinates include its tip. -/
namespace ForestLine.Executive.Packet
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ForestLine.Executable ParityExplore ParitySenderTrack ParitySenderPair
  ParityBud ParityBridge ParityLayout ParityPriceMotion ParityDefect
  ParityInvariantCuts
variable {F P : Type} {u : Input F P}

theorem cutFrom (u : Input F P) (ls : List Nat) :
    ∃ s, Cut u s ∧ ∀ x, s x = true ↔ x/2 ∈ ls := by
  induction ls with
  | nil => exact ⟨_,.none,by simp⟩
  | cons i is ih =>
    obtain ⟨s,d,eq⟩ := ih
    exact ⟨_,.union (.real i) d,fun x => by simp [eq]⟩

variable [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} (k : Packet u sc) {i j l x : Nat}

theorem zoneOnReal (l : Nat) (h : x/2 ∈ ids u) :
    k.q.zones l x = true ↔ if l = slot u then k.q.lines (x/2) else x/2 = l := by
  rw [k.q.zoneOld (Nat.le_of_lt (List.mem_range.mp h)),k.q.incidence _ h]

theorem cutTrace (l : Nat) : Cut u (k.q.zones l) := by
  classical
  let sel := fun d : Nat => if l = slot u then k.q.lines d else d = l
  obtain ⟨_,c,h⟩ := cutFrom u ((ids u).filter (fun d => decide (sel d)))
  refine .change c ?_
  intro x hx
  have m := (live_iff _ _).mp hx
  apply Bool.eq_iff_iff.mpr
  rw [h,List.mem_filter,decide_eq_true_eq,k.zoneOnReal l m]
  exact ⟨fun e => ⟨m,e⟩,And.right⟩

theorem sourceTrace {l d : Nat} (m : d ∈ ids u) (src : source k.raw.t.B d = true)
    (inc : if l = slot u then k.q.lines d else d = l) :
    ∃ a ∈ ParityCollision.lines u, ParityDefect.single k.p.B a = true ∧ k.q.zones l a.1 = true := by
  have e : (ParityCode.pair d).1/2 = d := by unfold ParityCode.pair; simp
  refine ⟨ParityCode.pair d,?_,src,?_⟩
  · rw [ParityPriceDigits.listed]
    exact List.mem_map.mpr ⟨d,m,rfl⟩
  rw [k.zoneOnReal l (e.symm ▸ m),e]
  exact inc

theorem tipAt (np : k.q.parent ≠ none) (m : tip u ∈ path k.p.atlas i j) :
    tip u ∈ RoutePlan.r k.p (path k.p.atlas i j) ++ RoutePlan.c k.p (path k.p.atlas i j) := by
  obtain ⟨r,pr⟩ := Option.ne_none_iff_exists'.mp np
  let L := path k.p.atlas i j
  have t : tip u ∈ dr (k.q.ds.map k.q.pairAt) ++ dc (k.q.ds.map k.q.pairAt) := by
    rw [k.q.slotsOf pr,Post.pack]
    split <;> simp [dr,dc]
  change tip u ∈ ParityBare.take (dr (k.q.ds.map k.q.pairAt)) L ++
    ParityBare.take (dc (k.q.ds.map k.q.pairAt)) L
  rw [ParityBare.take,ParityBare.take,←List.filter_append]
  exact List.mem_filter.mpr ⟨t,decide_eq_true m⟩

variable (f : meet k.p = some (i,j)) (diff : root k.p.units i ≠ root k.p.units j)
include f diff in
theorem exchangeShape : ParityInvariantCuts.Shape (k.exchange f diff) := by
  refine ⟨k.q.noDup,fun l _ => k.cutTrace l,?_⟩
  intro l m _
  rcases k.q.every.mp m with rfl|old
  · cases k.read.chosen.ready with
    | source _ _ d inc src _ =>
      exact .inr (.inr (k.sourceTrace (l:=slot u) (k.q.reached _ inc).1 src (by simpa using inc)))
    | normal r _ pr _ _ _ _ _ _ =>
      have np : k.q.parent ≠ none := by rw [pr]; simp
      by_cases t : tip u ∈ path k.p.atlas i j
      · exact .inr (.inl ⟨tip u,k.tipAt np t,k.q.zoneTipOn np⟩)
      exact .inl (k.oldKey.mpr ⟨rfl,np,t⟩)
  have src := (enabled u k.raw.t l old).2
  exact .inr (.inr (k.sourceTrace (l:=l) (List.mem_filter.mp old).1 src
    (by rw [ite_eq_right (ForestLine.slots _ old)])))

#print axioms cutFrom
#print axioms zoneOnReal
#print axioms cutTrace
#print axioms sourceTrace
#print axioms tipAt
#print axioms exchangeShape

end ForestLine.Executive.Packet
