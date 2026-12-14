import PortChartBorderWord

/-!
# Odd local traces from actual paired occupancy

For a reached non-root block we store only a word and its unique tight
matching after deleting the exit. The exact real-pair and dummy-pair
occupancy and the rule for visiting masks force all odd trace equations,
including cuts that are still at zero price when the word is formed.
-/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityBare ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
open ForestLine (Touch)
variable {F P : Type} {u : Input F P} {a : Desk F P} {s : Frontline F P}
  {mark : Nat → Option Nat} {w : Books P} {i j x y k : Nat} {d : Diary}
  {L H : List Nat}

open ParityBR ParityBRUnique ParitySenderCuts
variable {r t b : Nat} {c : Cutout} {xs : Nat→List Nat}

structure Bundle (u : Input F P) (w : Books P) (L : List Nat) : Prop where
  real : ∀ e∈graph u,e.1∈L ↔ e.2∈L
  saved : w.Visits L

theorem Bundle.append (p : Bundle u w L) (q : Bundle u w H) : Bundle u w (L++H) := by
  refine ⟨?_,p.saved.append q.saved⟩
  intro e m
  simp only [List.mem_append,p.real _ m,q.real _ m]

theorem counted (nd : L.Nodup) (inH : L⊆H) (nH : H.Nodup) (S : Nat→Bool) :
    pop S L=pop (fun i=>if i∈L then S i else false) H := by
  let M := fun i=>if i∈L then S i else false
  have perm : (L.filter S).Perm (H.filter M) := by
    apply ParityInitBest.rearrange (nd.filter _) (nH.filter _)
    intro i
    by_cases e : i∈L
    · simp [M,e,inH e]
    simp [M,e]
  rw [popLength,popLength]
  exact perm.length_eq

variable [Field F] [DecidableEq F]
theorem Bundle.parity (p : Bundle u w L) (net : Network u a mark w)
    (g : a.shelf.Grounded (normalized u) u.rows (ends (graph u)))
    (nd : L.Nodup) (axis : L ⊆ a.shelf.axes) (m : k∈w.cs) :
    ParitySenderCuts.Odd (w.sets k) L := by
  intro nz
  have seen := (p.saved.crosses net m).mp nz
  let M := fun i=>if i∈L then w.sets k i else false
  have real : ∀ e∈graph u,M e.1=M e.2 := by
    intro e me
    simp only [M,p.real _ me,net.real k m _ me]
  have own : ∀ j∈w.cs,M (w.link j).1≠M (w.link j).2 ↔ k=j := by
    intro j mj
    have both := (p.saved j mj).1
    by_cases yes : (w.link j).1∈L
    · simpa only [M,ite_eq_left yes,ite_eq_left (both.mp yes)] using net.own k m j mj
    have ne : k≠j := fun e=>yes (e ▸ seen)
    have off := mt both.mpr yes
    simp only [M,ite_eq_right off,ite_eq_right yes,ne_eq,ne,not_true_eq_false]
  rw [counted nd axis g.sparse.1,pop_perm _ net.layout.order,ParityOptimal.pop_append,
    ←pop_perm _ g.part]
  have ordinary := crossing_parity M (graph u)
  rw [no_cross M _ real] at ordinary
  have dummy := crossing_parity M w.ds
  rw [Books.ds,own_dummy _ _ _ _ net.unique m own] at dummy
  change (pop M _+pop M (ends (w.cs.map w.link)))%2=1
  omega

theorem singletonOdd (S : Nat→Bool) (i : Nat) : Odd S [i] := by
  cases h : S i <;> simp [Odd,pop,h]

theorem portFromWord {G : Graph Nat} (ndi : L.Nodup) (mem : i∈L)
    (uni : Unique G (holes L i))
    (od : ∀ S,G.pos (fun j=>S j=true) → Odd S L) : Port G L L i := by
  have old := uni
  obtain ⟨m,M,_⟩ := old
  have h := even M (ndi.erase i) (fun _ a=>(ndi.mem_erase_iff.mp a).symm)
    (fun j mj=>ndi.mem_erase_iff.mpr (M.maps _ (ndi.mem_erase_iff.mp mj).symm).symm)
  rw [List.length_erase_of_mem mem] at h
  have pos := List.length_pos_of_mem mem
  refine ⟨ndi,by omega,uni,fun _ _ _ _ _ _ v _=>v,?_⟩
  intro C c ci
  classical
  let S := fun j=>decide (C j)
  have same : (fun j=>S j=true)=C := by funext j;simp [S]
  have ne : pop S L≠0 := fun e=>(ParityTight.zero _).mp e _ mem (decide_eq_true ci)
  refine ⟨L.filter S,ndi.filter _,?_,fun j=>by simp [S]⟩
  rw [←popLength]
  exact od S (same.symm ▸ c) ne

variable [IntModule P] [LE P]

/-- A forward occupied word. The outer bud is not in the exit side. -/
structure Ward (u : Input F P) (a : Desk F P) (w : Books P) (i b : Nat) (L : List Nat) : Prop where
  here : i∈L
  nd : (b::L).Nodup
  axis : L⊆a.shelf.axes
  group : ∀ j∈L,a.s.g.block j=a.s.g.block i
  whole : Bundle u w (b::L)
  only : Unique (w.wires a) (holes L i)

theorem Ward.traces (q : Ward u a w i b L) (net : Network u a mark w)
    (g : a.shelf.Grounded (normalized u) u.rows (ends (graph u)))
    (mb : mark (a.s.g.block i)=some b) (S : Nat→Bool)
    (pos : (w.wires a).pos (fun j=>S j=true)) : Odd S L := by
  obtain ⟨k,m,_,e⟩ := pos
  have eq : S=w.sets k := by
    funext j
    exact Bool.eq_iff_iff.mpr (Iff.of_eq (congrFun e j))
  subst S
  have tip := net.marks _ _ mb
  have sub : b::L⊆a.shelf.axes := by
    intro j mj
    rcases List.mem_cons.mp mj with rfl|p
    · exact tip.1
    exact q.axis p
  have h := q.whole.parity net g q.nd sub m
  simpa only [Odd,pop,tip.2.2 _ m,Bool.toNat_false,Nat.zero_add] using h

#print axioms Bundle.append
#print axioms counted
#print axioms Bundle.parity
#print axioms singletonOdd
#print axioms portFromWord
#print axioms Ward.traces
end PortChart.Exit
