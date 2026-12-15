import PortChartWord
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The incoming half of the last unit may be replaced by the old
word for any other candidate. The signed suffix is obtained by reattaching
the replacement to the alternating bridge using the positive local cut.
We explicitly exclude the retained outgoing half from that cut. -/
namespace PortChart.Exit.Branch
open ParitySenderTrack ParitySenderPair ParityGuard ParityUnits ParityBR ParityBRUnique
open ForestLine.Executable (Cutout Fork pointOn)
variable {Q : Type} {g : Frame Nat Nat Q} {u : Units g Nat} {c : Cutout}
  {G : Graph Nat} {v w x y r i j z k : Nat} {as bs W J xs ys L H : List Nat}
  {A : Atlas u G}
open ParityGrowthFork
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000


structure Passage (g : Frame Nat Nat Q) (G : Graph Nat) (J : List Nat) (z w : Nat)
    (L : List Nat) : Prop where
  target : w∈L
  unit : Port G L L w
  group : ∀ j∈L, g.block j=g.block z
  free : ∀ j∈L, j∉J
  wall : Few (fun i=>i∈L) ∨
    ∃ C, G.pos C ∧ (∀ i∈L,C i) ∧ (∀ i∈J, ¬C i)

namespace Passage
variable (p : Passage g G (A.J z) z w L)
include p

theorem exclude (m : i∈H) (lock : ∀ j∈H, g.block j=g.block z → j∈A.J z) :
    i∉L := fun mi=>p.free i mi (lock _ m (p.group _ mi))

theorem plug (d : Local A) (nest : Nest G)
    (rest : Unique G (fun i=>i∈H))
    (lock : ∀ j∈H, g.block j=g.block z → j∈A.J z)
    (both : ∀ i, i∈W ↔ i∈H ∨ i∈L) :
    Unique G (holes W w) := by
  have inc : L ⊆ W := fun _ m=>(both _).mpr (.inr m)
  have cut : OneCut G W L := by
    rcases p.wall with few|⟨C,pos,all,off⟩
    · exact .inl few
    refine .inr ⟨C,pos,fun i mi=>⟨fun ci=>?_,all i⟩⟩
    apply ((both _).mp mi).resolve_left
    intro mh
    have same := d.confined C pos i w ci (all w p.target)
    exact off i (lock _ mh (same.trans (p.group _ p.target))) ci
  apply br4 nest inc p.target cut p.unit.nd p.unit.odd p.unit.child.unique
  apply retype _ rest
  exact fun i=>⟨fun m=>⟨(both _).mpr (.inl m),p.exclude m lock⟩,
    fun e=>((both _).mp e.1).resolve_right e.2⟩

end Passage

/-- The only overlap between the two options is a shared outlet
with two distinct sending labels. A negative unit never has two. -/
theorem Twin.reverseSingle {us : List Nat} (s : Twin u r x y (us++z::xs) ys c)
    (away : g.block z∉ys.map g.block) :
    ((r::ys).map g.block ++ (z::xs).map g.block).Nodup := by
  have first := s.first
  obtain ⟨_,rest⟩ := splitAt first
  have sub (k : Nat) (m : k∈(z::xs).map g.block) :
      k∈(us++z::xs).map g.block := by
    rw [List.map_append]
    exact List.mem_append_right _ m
  have zf : g.block z∈(us++z::xs).map g.block := sub _ List.mem_cons_self
  have second : ((z::xs).map g.block).Nodup :=
    List.nodup_cons.mpr ⟨fun h=>Nat.lt_irrefl _ (higherThan rest h),simple rest⟩
  have outer : ((r::ys).map g.block).Nodup :=
    List.nodup_cons.mpr ⟨fun h=>Nat.lt_irrefl _ (higherThan s.other h),simple s.other⟩
  refine List.nodup_append.mpr ⟨outer,second,?_⟩
  rintro k mk j mj rfl
  rcases List.mem_cons.mp mk with eq|past
  · subst k
    exact Nat.lt_irrefl _ (higherThan first (sub _ mj))
  have overlap := s.overlap k (sub _ mj) past
  rcases List.mem_cons.mp mj with eq|after
  · exact away (eq ▸ past)
  exact Nat.not_le.mpr (higherThan rest after) (overlap.2 _ zf)

theorem Twin.signedSuffix (p : Twin u r x y (as++z::xs) ys c)
    (away : g.block z∉ys.map g.block) : Roll u c (ys++z::xs) := by
  have h := p.reverseSingle away
  rw [List.map_cons,List.cons_append,List.nodup_cons] at h
  refine ⟨by rw [List.map_append];exact h.2,?_⟩
  intro i m
  rcases List.mem_append.mp m with left|right
  · exact p.rightSeen left
  exact p.seen (List.mem_append_right _ right)

theorem Twin.locked (p : Twin u r x y (as++z::xs) ys c)
    (away : g.block z∉ys.map g.block) :
    ∀ j∈r::(tail A ys++arm A z xs),g.block j=g.block z→j∈A.J z := by
  obtain ⟨_,rest⟩ := splitAt p.first
  intro j mj eq
  rcases List.mem_cons.mp mj with h|h
  · subst j
    have m : g.block z∈(as++z::xs).map g.block :=
      List.mem_map_of_mem (List.mem_append_right _ List.mem_cons_self)
    exact False.elim (Nat.lt_irrefl _ (eq.symm ▸ higherThan p.first m))
  rcases List.mem_append.mp h with l|r
  · have roll : Roll u c ys := ⟨simple p.other,fun _ m=>p.rightSeen m⟩
    exact False.elim (away (eq ▸ roll.mask (A:=A) l))
  apply (List.mem_append.mp r).resolve_right
  intro later
  have bad := deeper A rest later
  rw [eq] at bad
  exact Nat.lt_irrefl _ bad

#print axioms Passage.plug
#print axioms Twin.signedSuffix
#print axioms Twin.locked
end PortChart.Exit.Branch

