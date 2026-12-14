import ForestGates

/-! The layout witness for a second collision across distinct roots.
It supports all lengths and orientations of the first contraction,
arbitrary resumed discoveries and positive price moves, and both
possibilities for survival of its physical normal pair. -/
namespace ForestLine.Executive.Packet
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ParityBud ParityGuard ForestLine.Executable ParityExplore ParityBridge ParityLayout
  ParityPriceMotion ParityConnectGate ParityPeelPass ParitySenderTrack ParitySenderPair
variable {F P : Type} {u : Input F P}
  [IntModule P] [LE P] [DecidableLE P] [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  {w : Certificate u sc t z} {x y i j k l : Nat}

variable (a : Packet u sc) (f : meet a.p = some (i,j))
  (diff : root a.p.units i ≠ root a.p.units j)

include f diff in
theorem keptMiss (m : k ∈ a.oldKeys i j) :
    pop (a.q.zones k) (path a.p.atlas i j) = 0 := by
  obtain ⟨rfl,np,no⟩ := a.oldKey.mp m
  have mem : slot u ∈ a.p.dual.cs := a.q.every.mpr (.inl rfl)
  rw [RouteDual.count a.agree (RoutePlan.onAxis a.valid f diff) mem]
  exact Classical.byContradiction (fun pay => no ((a.touched f np).mp pay))

include f diff in
theorem freshGate (m : k ∈ a.newKeys i j) : a.gate i j k = a.q.newGate k := by
  have no : k ∉ a.oldKeys i j := fun h => (a.newKey.mp m).2.2 (a.keptMiss f diff h)
  exact dite_eq_right no

include f diff in
theorem freshLabels :
    let gates := (a.newKeys i j).map (a.gate i j)
    (ParityExplore.axis a.p ++ (gates.map Gate.col ++ gates.map Gate.row)).Nodup := by
  have small : ∀ x ∈ ParityExplore.axis a.p, x/2 < slot u + 1 :=
    fun _ m => Nat.lt_succ_of_le (a.bound m)
  have h := ParityBare.fresh a.valid.nd small (a.distinctNew (i:=i) (j:=j))
  have names (p : Gate Nat → Nat) (same : ∀ k, p (a.q.newGate k) =
      p (ParityBare.door (slot u+1) k)) :
      ((a.newKeys i j).map (a.gate i j)).map p =
        ((a.newKeys i j).map (ParityBare.door (slot u+1))).map p := by
    rw [List.map_map,List.map_map]
    apply List.map_congr_left
    intro k m
    simp only [Function.comp_apply,a.freshGate f diff m,same]
  dsimp only
  rw [names Gate.col (fun _ => rfl),names Gate.row (fun _ => rfl)]
  exact h

include f diff in
theorem slots :
    let L := path a.p.atlas i j
    ParitySenderCuts.Slots (RouteDual.dual a.agree (RoutePlan.rows a.p L) (RoutePlan.cols a.p L))
      (ParityBare.swap a.p.B a.p.N L) (ParityBare.swap a.p.N a.p.B L)
      (ParityBare.stay a.p.B L) (ParityBare.take a.p.B L) (ParityBare.take a.p.N L)
      (a.gate i j) (a.oldKeys i j) (a.newKeys i j) := by
  obtain ⟨rows,cols,balance⟩ := a.rowsCols f
  have pr := RoutePlan.partition a.valid f diff
  refine ⟨RoutePlan.labels balance (a.freshLabels f diff),rows,cols,
    a.q.nested,fun _ m => a.ports m,a.oldOrder,a.newOrder,?_,?_,
    fun _ m => a.keepSafe m,fun _ m => a.keepTight m⟩
  · intro l m
    rw [←pop_perm _ pr]
    exact a.keptMiss f diff m
  intro l
  rw [←pop_perm _ pr]
  exact a.newKey

#print axioms keptMiss
#print axioms freshGate
#print axioms freshLabels
#print axioms slots
end ForestLine.Executive.Packet
