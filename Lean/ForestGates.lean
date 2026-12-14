import ForestContainment
import ForestPacketPath

/-! Gate list extracted from the actual computed second-collision
path. A normal gate is retained only on a miss; a slot belonging to
a source block has no physical dummy pair until replacement. -/
namespace ForestLine.Executive.Packet
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ParityBud ParityGuard ForestLine.Executable ParityExplore ParityBridge ParityLayout
  ParityPriceMotion ParityConnectGate ParityPeelPass ParitySenderTrack ParitySenderPair
variable {F P : Type} {u : Input F P}
  [IntModule P] [LE P] [DecidableLE P] [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  {w : Certificate u sc t z} {x y i j k l : Nat}
variable (a : Packet u sc)

noncomputable def oldKeys (i j : Nat) :=
  if tip u ∈ path a.p.atlas i j then [] else a.q.ds

noncomputable def newKeys (i j : Nat) :=
  (cuts u a.raw.t ++ [slot u]).filter (fun k =>
    decide (¬ a.p.dual.q k ≤ 0 ∧ pop (a.q.zones k) (path a.p.atlas i j) ≠ 0))

theorem oldKey : k ∈ a.oldKeys i j ↔
    k = slot u ∧ a.q.parent ≠ none ∧ tip u ∉ path a.p.atlas i j := by
  by_cases m : tip u ∈ path a.p.atlas i j <;> simp [oldKeys,m,a.q.slotDs]

theorem newKey : k ∈ a.newKeys i j ↔
    k ∈ a.q.cs ∧ 0 < a.p.dual.q k ∧ pop (a.q.zones k) (path a.p.atlas i j) ≠ 0 := by
  simp only [newKeys,List.mem_filter,List.mem_append,List.mem_singleton,decide_eq_true_eq,
    a.q.every]
  grind

noncomputable def gate (i j k : Nat) :=
  if m : k ∈ a.oldKeys i j then a.q.oldGate (a.oldKey.mp m).2.1 else a.q.newGate k

theorem retained (m : k ∈ a.oldKeys i j) :
    ((a.gate i j k).row,(a.gate i j k).col) = a.q.pairAt k := by
  rw [gate,dite_eq_left m]
  exact congrArg a.q.pairAt (a.oldKey.mp m).1.symm

theorem wired (m : k ∈ a.q.cs) : Ports a.q.zones a.q.cs (a.gate i j) k := by
  by_cases h : k ∈ a.oldKeys i j
  · obtain ⟨rfl,np,_⟩ := a.oldKey.mp h
    have g := a.q.oldPorts np
    exact ⟨m,by rw [gate,dite_eq_left h]; exact g.same,by rw [gate,dite_eq_left h]; exact g.other⟩
  have g := a.q.newPorts m
  exact ⟨m,by rw [gate,dite_eq_right h]; exact g.same,by rw [gate,dite_eq_right h]; exact g.other⟩

theorem keepSafe (m : k ∈ a.oldKeys i j) : Secure a.p.M (a.gate i j k) := by
  rw [gate,dite_eq_left m]
  exact a.q.oldSecure a.cert.pending.1 (a.oldKey.mp m).2.1

theorem keepTight (m : k ∈ a.oldKeys i j) :
    sep a.q.zones a.p.dual.q a.p.dual.cs (a.gate i j k).row (a.gate i j k).col =
      a.p.dual.h (a.gate i j k).row + a.p.dual.h (a.gate i j k).col := by
  rw [gate,dite_eq_left m]
  exact a.q.oldTight a.col.chronicle.market (a.oldKey.mp m).2.1

theorem oldOrder : (a.oldKeys i j).Pairwise (fun x y => ¬ Below a.q.zones y x) := by
  simp only [oldKeys,Post.ds]
  split
  · exact .nil
  split <;> simp

theorem newOrder : (a.newKeys i j).Pairwise (fun x y => ¬ Below a.q.zones y x) :=
  a.q.bottomUp.filter _

theorem distinctNew : (a.newKeys i j).Nodup := by
  apply List.Pairwise.filter
  exact List.nodup_append.mpr ⟨nodup u a.raw.t,by simp,fun x hx y hy e =>
    slots _ hx (e.trans (List.mem_singleton.mp hy))⟩

theorem ports (m : k ∈ a.oldKeys i j ++ a.newKeys i j) :
    Ports a.q.zones a.p.dual.cs (a.gate i j) k :=
  a.wired ((List.mem_append.mp m).elim (fun h => a.q.every.mpr (.inl (a.oldKey.mp h).1))
    (fun h => (a.newKey.mp h).1))

theorem rowsCols (f : meet a.p = some (i,j)) :
    let L := path a.p.atlas i j
    ((a.oldKeys i j).map (a.gate i j)).map Gate.row = RoutePlan.d a.p L ∧
    ((a.oldKeys i j).map (a.gate i j)).map Gate.col = RoutePlan.e a.p L ∧
    (RoutePlan.r a.p L).length = (RoutePlan.c a.p L).length := by
  let L := path a.p.atlas i j
  change _ = ParityBare.stay (dr (a.q.ds.map a.q.pairAt)) L ∧
    _ = ParityBare.stay (dc (a.q.ds.map a.q.pairAt)) L ∧
    (ParityBare.take (dr (a.q.ds.map a.q.pairAt)) L).length =
      (ParityBare.take (dc (a.q.ds.map a.q.pairAt)) L).length
  have paired : tip u ∈ L ↔ bud u ∈ L := a.paired f
  cases pr : a.q.parent with
  | none => simp [oldKeys,Post.ds,pr,dr,dc,ParityBare.take,ParityBare.stay]
  | some r =>
    have pair : a.q.pairAt (slot u) = Post.pack a.raw.t u r.val := by
      rw [Post.pairAt,ite_eq_left rfl,pr]; rfl
    have ld : a.q.ds = [slot u] := by simp [Post.ds,pr]
    by_cases yes : tip u ∈ L
    · have old : a.oldKeys i j = [] := ite_eq_left yes
      rw [old,ld]
      simp only [List.map_cons,List.map_nil,pair,Post.pack]
      split <;> simp [dr,dc,ParityBare.take,ParityBare.stay,yes,paired.mp yes]
    have old : a.oldKeys i j = [slot u] := (ite_eq_right yes).trans ld
    have ret := a.retained (i:=i) (j:=j) (k:=slot u) (by rw [old]; simp)
    rw [old,ld]
    have no : bud u ∉ L := fun h => yes (paired.mpr h)
    have rr : (a.gate i j (slot u)).row = (a.q.pairAt (slot u)).1 := congrArg Prod.fst ret
    have cc : (a.gate i j (slot u)).col = (a.q.pairAt (slot u)).2 := congrArg Prod.snd ret
    simp only [List.map_cons,List.map_nil,rr,cc,pair,Post.pack]
    split <;> simp [dr,dc,ParityBare.take,ParityBare.stay,yes,no]

#print axioms oldKey
#print axioms newKey
#print axioms retained
#print axioms wired
#print axioms keepSafe
#print axioms keepTight
#print axioms oldOrder
#print axioms newOrder
#print axioms distinctNew
#print axioms ports
#print axioms rowsCols
end ForestLine.Executive.Packet
