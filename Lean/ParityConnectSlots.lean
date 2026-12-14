import ParityConnectGate

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Use the touched positive cuts themselves as indices for the new list.
An untouched pair keeps its old orientation. All listed names are on a
common universe and may be distinct from the old visited dummy names. -/
namespace ParityConnectSlots
open Lean.Grind ParityPeelPass ParityGateGeo ParityFixDual ParityBud ParityGateSum
  ParityConnectGate

variable {V K P : Type} {S : K → V → Bool} {cs old new : List K} {g : K → Gate V}
  {X Y : List V} {i j k : K} {q : K → P}

/-- It is harmless to specify the function at unused indices, where
we shall never depend on it. -/
def prepare (S : K → V → Bool) (g : K → Gate V) (X Y : List V) (k : K) : Gate V :=
  if pop (S k) (X++Y) = 0 then g k else turn X Y (g k)

theorem carried (p : Ports S cs g i) : Ports S cs (prepare S g X Y) i := by
  refine ⟨p.mem,?_,?_⟩
  · intro v
    unfold prepare turn
    split
    · exact p.same v
    · split
      · exact p.same v
      · have t := p.same v
        unfold inside at *
        cases a : (g i).mark v <;> cases b : (g i).tipRow <;> simp [swapGate,a,b] at * <;> grind
  · intro k hk ne
    unfold prepare turn
    split
    · exact p.other k hk ne
    · split
      · exact p.other k hk ne
      · exact (p.other k hk ne).symm

def names (xs : List (Gate V)) := xs.map Gate.row ++ xs.map Gate.col

theorem endsNames (xs : List (Gate V)) :
    (names xs).Perm (ends (wires xs)) := by
  simpa only [names,ParityLayout.dr,ParityLayout.dc,wires,List.map_map,Function.comp_def]
    using ParityLayout.split_dummy (wires xs)

theorem sameNames (S : K → V → Bool) (g : K → Gate V) (X Y : List V) (ks : List K) :
    (names (ks.map (prepare S g X Y))).Perm (names (ks.map g)) := by
  apply (endsNames _).trans
  apply List.Perm.trans _ (endsNames _).symm
  induction ks with
  | nil => exact List.Perm.refl _
  | cons k ks ih =>
    change ((prepare S g X Y k).row :: (prepare S g X Y k).col :: _).Perm
      ((g k).row :: (g k).col :: _)
    unfold prepare turn
    split
    · exact (ih.cons _).cons _
    · split
      · exact (ih.cons _).cons _
      · exact ((ih.cons _).cons _).trans (List.Perm.swap _ _ _)

variable [IntModule P] [LT P]

/-- The old pair list omits visited old dummy pairs. The latter are in
the path itself. Both keyed lists are enumerated with children first. -/
structure Scan (S : K → V → Bool) (q : K → P) (cs : List K)
    (g : K → Gate V) (X Y : List V) (old new : List K) : Prop where
  lam : Laminar S cs
  ports : ∀ k ∈ old++new, Ports S cs g k
  oldOrder : old.Pairwise (fun i j => ¬Below S j i)
  newOrder : new.Pairwise (fun i j => ¬Below S j i)
  missed : ∀ k ∈ old, pop (S k) (X++Y) = 0
  select : ∀ k, k ∈ new ↔ k ∈ cs ∧ 0 < q k ∧ pop (S k) (X++Y) ≠ 0
  odd : ∀ k ∈ cs, 0 < q k → pop (S k) (X++Y) ≠ 0 → pop (S k) (X++Y) % 2 = 1

variable (z : Scan S q cs g X Y old new)
include z

theorem order : (old++new).Pairwise (fun i j => ¬Below S j i) := by
  refine List.pairwise_append.mpr ⟨z.oldOrder,z.newOrder,?_⟩
  intro i hi j hj sub
  apply ((z.select j).mp hj).2.2
  exact (ParityTight.zero _).mpr fun x hx he =>
    (ParityTight.zero _).mp (z.missed i hi) x hx (sub x he)

theorem retained (h : k ∈ old) : prepare S g X Y k = g k := by
  unfold prepare
  rw [if_pos (z.missed k h)]

theorem orient (size : X.length = Y.length) :
    ∀ p ∈ new.map (prepare S g X Y), ParitySelect.bias X Y p := by
  intro p hp
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hp
  obtain ⟨m,positive,t⟩ := (z.select k).mp hk
  rw [prepare,if_neg t]
  exact oddTurn _ (S k) (z.ports k (List.mem_append.mpr (.inr hk))).same size
    (z.odd _ m positive t)

theorem cover : Cover S q cs X Y (new.map (prepare S g X Y)) := by
  intro k hk pos
  let f := prepare S g X Y
  let t := fun j => ((f j).row, (f j).col)
  have joint (j) (hj : j ∈ new) : S k (t j).1 ≠ S k (t j).2 ↔ k = j :=
    splitKey (carried (z.ports j (List.mem_append.mpr (.inr hj)))) hk
  rw [wires,List.map_map]
  by_cases h : pop (S k) (X++Y) = 0
  · rw [h]
    apply ParityLayout.no_cross
    intro e he
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
    exact Classical.byContradiction fun he =>
      ((z.select j).mp hj).2.2 (by rwa [←(joint j hj).mp he])
  · rw [z.odd k hk pos h]
    have nd : new.Nodup := z.newOrder.imp fun {i j} hh e =>
      hh (by subst j; exact fun _ a => a)
    exact ParityLayout.own_dummy (S k) t k new nd ((z.select k).mpr ⟨hk,pos,h⟩) joint

theorem before (nd : (names ((old++new).map g)).Nodup) :
    (old.map g ++ new.map (prepare S g X Y)).Pairwise Before := by
  have keep : old.map g = old.map (prepare S g X Y) :=
    List.map_congr_left (fun _ h => (retained z h).symm)
  rw [keep,← List.map_append]
  let f := prepare S g X Y
  have allP (k) (hk : k ∈ old++new) : Ports S cs f k := carried (z.ports _ hk)
  have kept := (sameNames S g X Y (old++new)).nodup_iff.mpr nd
  obtain ⟨r,c,_⟩ := List.nodup_append.mp kept
  have rows := List.pairwise_map.mp (List.pairwise_map.mp r)
  have cols := List.pairwise_map.mp (List.pairwise_map.mp c)
  apply List.pairwise_map.mpr
  exact ((order z).and (rows.and cols)).imp_of_mem fun a b h =>
    earlier z.lam (allP _ a) (allP _ b) h.1 (Ne.symm h.2.1) (Ne.symm h.2.2)

#print axioms carried
#print axioms endsNames
#print axioms sameNames
#print axioms order
#print axioms retained
#print axioms orient
#print axioms cover
#print axioms before
end ParityConnectSlots
