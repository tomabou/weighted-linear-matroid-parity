import BoardRerootTable
/-!
# Geometry of a released shelf without positive-price assumptions

This is the structural part of the RackPoints, RackHead and RackBlock
arguments, generalized from Vault to a purely combinatorial Shell.
Freshly split or still frozen cuts can have zero price. No charge,
positivity, matching or post-augmentation certificate is required.
-/
namespace PortChart.Exit.Reopen
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityConnectGate (Below Laminar)
variable {F P : Type} [Field F] [DecidableEq F]
  {u : Input F P} {i j k l r t b d : Nat}
  {g : ForestLine.Executable.Shelf F} {w : Books P}

structure Shell (u : Input F P) (g : ForestLine.Executable.Shelf F) (w : Books P) : Prop where
  grounded : g.Grounded (normalized u) u.rows (ends (graph u))
  layout : g.Layout w.ds
  top : Topology w
  own : ∀ k∈w.cs,∀ l∈w.cs,w.sets k (w.link l).1≠w.sets k (w.link l).2 ↔ k=l
  real : ∀ k∈w.cs,∀ e∈graph u,w.sets k e.1=w.sets k e.2

namespace Shell
variable (v : Shell u g w)
include v

theorem endsOf (m : k∈w.cs) : (w.link k).1∈g.D ∧ (w.link k).2∈g.E := by
  have l : w.link k∈w.ds := List.mem_map_of_mem m
  rw [v.layout.1,v.layout.2]
  exact ⟨List.mem_map_of_mem l,List.mem_map_of_mem l⟩

theorem budSpare (m : k∈w.cs) : bud w k∈g.D ∨ bud w k∈g.E := by
  have e := endsOf v m
  unfold bud
  split <;> grind

theorem budAxis (m : k∈w.cs) : bud w k∈g.axes := by
  rcases budSpare v m with left|right
  · exact List.mem_append_left _ (List.mem_append_right _ left)
  exact List.mem_append_right _ (List.mem_append_right _ right)

theorem exclusive (m : k∈w.cs) : w.sets k (bud w k)=false ∧ w.sets k (tip w k)=true := by
  have ne := (v.own _ m _ m).mpr rfl
  unfold bud tip
  split <;> grind

theorem shared (m : k∈w.cs) (n : l∈w.cs) (ne : k≠l) :
    w.sets l (bud w k)=w.sets l (tip w k) := by
  have eq : w.sets l (w.link k).1=w.sets l (w.link k).2 :=
    Classical.byContradiction (fun h=>ne ((v.own _ n _ m).mp h).symm)
  unfold bud tip
  split <;> grind

theorem budUnique (m : k∈w.cs) (n : l∈w.cs) (eq : bud w k=bud w l) : k=l := by
  have nd := (grouping g.B g.N g.D g.E).nodup_iff.mp v.grounded.sparse.1
  obtain ⟨rd,cd,ne⟩ := List.nodup_append.mp (List.nodup_append.mp nd).2.1
  have rm := endsOf v m
  have rn := endsOf v n
  rw [v.layout.1,dr,Books.ds,List.map_map] at rd
  rw [v.layout.2,dc,Books.ds,List.map_map] at cd
  unfold bud at eq
  split at eq <;> split at eq
  · exact injection cd m n eq
  · exact False.elim (ne _ rn.1 _ rm.2 eq.symm)
  · exact False.elim (ne _ rm.1 _ rn.2 eq)
  exact injection rd m n eq

theorem budNotReal (m : k∈w.cs) (x : i∈ends (graph u)) : i≠bud w k := by
  have nd := (grouping g.B g.N g.D g.E).nodup_iff.mp v.grounded.sparse.1
  exact (List.nodup_append.mp nd).2.2 i (v.grounded.part.subset x) _
    (List.mem_append.mpr (budSpare v m))

theorem inside (m : k∈w.cs) (n : l∈w.cs) (ne : k≠l)
    (sub : Below w.sets k l) (atK : cabin w k i=true) : w.sets l i=true := by
  rcases cabin_iff.mp atK with hit|rfl
  · exact sub _ hit
  exact (shared v m n ne).trans (sub _ (exclusive v m).2)

theorem comparable (m : k∈w.cs) (n : l∈w.cs)
    (atK : cabin w k i=true) (atL : cabin w l i=true) :
    Below w.sets k l ∨ Below w.sets l k := by
  rcases v.top.lam k m l n with a|a|apart
  · exact .inl a
  · exact .inr a
  by_cases eq : k=l
  · subst l; exact .inl fun _ x=>x
  have no (x : Nat) (a : w.sets k x=true) (b : w.sets l x=true) : False :=
    Bool.false_ne_true ((apart x a).symm.trans b)
  apply False.elim
  rcases cabin_iff.mp atK with a|a <;> rcases cabin_iff.mp atL with b|b
  · exact no i a b
  · exact no _ ((shared v n m (Ne.symm eq)).symm.trans (b ▸ a)) (exclusive v n).2
  · exact no _ (exclusive v m).2 ((shared v m n eq).symm.trans (a ▸ b))
  exact eq (budUnique v m n (a.symm.trans b))

theorem topAt (on : headKey w i=some k) : Top w k := by
  have m : k∈w.cs := List.mem_of_find?_eq_some on
  refine ⟨m,?_⟩
  intro l n sub
  apply Classical.byContradiction
  intro ne
  obtain ⟨atK,first,last,eq,away⟩ := List.find?_eq_some_iff_append.mp on
  have atL : cabin w l i=true :=
    cabin_iff.mpr (.inl (inside v m n (Ne.symm ne) sub atK))
  have ord := List.pairwise_reverse.mp v.top.order
  rw [eq] at n ord
  rcases List.mem_append.mp n with early|late
  · exact Bool.false_ne_true ((show cabin w l i=false from by simpa only [Bool.not_eq_true'] using away l early).symm.trans atL)
  have rel := (List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1
  exact rel l ((List.mem_cons.mp late).resolve_left ne) sub

theorem topUnique (m : Top w k) (n : Top w l)
    (atK : cabin w k i=true) (atL : cabin w l i=true) : k=l := by
  rcases comparable v m.1 n.1 atK atL with sub|sub
  · exact (m.2 _ n.1 sub).symm
  exact n.2 _ m.1 sub

theorem headKey_iff : headKey w i=some k ↔ Top w k ∧ cabin w k i=true := by
  refine ⟨fun on=>⟨topAt v on,List.find?_some (p:=fun z=>cabin w z i) on⟩,?_⟩
  rintro ⟨m,atK⟩
  cases eq : headKey w i with
  | none => exact False.elim (List.find?_eq_none.mp eq k m.1 atK)
  | some l => exact congrArg some (topUnique v (topAt v eq) m (List.find?_some (p:=fun z=>cabin w z i) eq) atK)

theorem ownerOf (m : k∈w.cs) (atK : cabin w k i=true) :
    ∃ l,headKey w i=some l ∧ Below w.sets k l := by
  cases eq : headKey w i with
  | none => exact False.elim (List.find?_eq_none.mp eq k m atK)
  | some l =>
    have top := topAt v eq
    refine ⟨l,rfl,?_⟩
    rcases comparable v m top.1 atK (List.find?_some (p:=fun z=>cabin w z i) eq) with sub|sub
    · exact sub
    rw [top.2 _ m sub]
    exact fun _ x=>x

theorem together (m : k∈w.cs) (atK : cabin w k i=true) (atJ : cabin w k j=true) :
    headKey w i=headKey w j := by
  obtain ⟨l,eq,sub⟩ := ownerOf v m atK
  rw [eq]
  apply Eq.symm
  have top := topAt v eq
  refine (headKey_iff v).mpr ⟨top,?_⟩
  by_cases e : k=l
  · exact e ▸ atJ
  exact cabin_iff.mpr (.inl (inside v m top.1 e sub atJ))

theorem outside (m : Top w k) (n : l∈w.cs) : w.sets l (bud w k)=false := by
  by_cases e : l=k
  · subst l;exact (exclusive v m.1).1
  apply Bool.eq_false_iff.mpr
  intro hit
  rcases comparable v m.1 n (cabin_iff.mpr (.inr rfl)) (cabin_iff.mpr (.inl hit)) with sub|sub
  · exact e (m.2 _ n sub)
  exact Bool.false_ne_true ((exclusive v m.1).1.symm.trans (sub _ hit))

theorem gateSide (m : k∈w.cs) :
    cabin w k (w.link k).1=true ∧ cabin w k (w.link k).2=true := by
  have ne := (v.own _ m _ m).mpr rfl
  rw [cabin_iff,cabin_iff]
  unfold bud
  split <;> grind

theorem gateTop (m : k∈w.cs) :
    ∃ l, headKey w (w.link k).1=some l ∧ headKey w (w.link k).2=some l ∧ Top w l := by
  have p := gateSide v m
  obtain ⟨l,e,_⟩ := ownerOf v m p.1
  exact ⟨l,e,(together v m p.2 p.1).trans e,topAt v e⟩

theorem freeReal (on : i∈g.axes) (free : headKey w i=none) : i∈ends (graph u) := by
  have axis := v.layout.order.subset on
  rcases List.mem_append.mp axis with old|new
  · exact v.grounded.part.mem_iff.mpr old
  have hit := (split_dummy w.ds).mem_iff.mpr new
  simp only [dr,dc,Books.ds,List.mem_append,List.mem_map] at hit
  rcases hit with ⟨_,⟨l,m,rfl⟩,rfl⟩|⟨_,⟨l,m,rfl⟩,rfl⟩
  · exact False.elim (List.find?_eq_none.mp free _ m (gateSide v m).1)
  exact False.elim (List.find?_eq_none.mp free _ m (gateSide v m).2)

theorem realGate {e : Nat × Nat} (he : e∈graph u) :
    headKey w e.1=headKey w e.2 := by
  have halves := bothEnds he
  have same (k : Nat) (m : k∈w.cs) : cabin w k e.1=true ↔ cabin w k e.2=true := by
    rw [cabin_iff,cabin_iff,or_iff_left (budNotReal v m halves.1),
      or_iff_left (budNotReal v m halves.2),v.real k m e he]
  cases eq : headKey w e.1 with
  | some k =>
    obtain ⟨top,inK⟩ := (headKey_iff v).mp eq
    exact ((headKey_iff v).mpr ⟨top,(same _ top.1).mp inK⟩).symm
  | none =>
    symm
    exact List.find?_eq_none.mpr fun k m hit => List.find?_eq_none.mp eq k m ((same k m).mpr hit)

theorem sameBlock (m : k∈w.cs) (on : cabin w k i=true) (same : cabin w k j=true) :
    block u w i=block u w j := by
  obtain ⟨l,p,_⟩ := ownerOf v m on
  rw [block,block,together v m same on,p]

theorem markerTop (top : Top w k) :
    marker u w (grand u + k)=some (bud w k) := by
  have key := (headKey_iff v (i:=bud w k)).mpr ⟨top,cabin_iff.mpr (.inr rfl)⟩
  simp only [marker,Nat.add_sub_cancel_left,key,and_true,Nat.le_add_right,ite_true]

theorem markerAt (on : marker u w j=some i) :
    ∃ k, Top w k ∧ j=grand u+k ∧ i=bud w k := by
  simp only [marker] at on
  split at on
  next h =>
    exact ⟨_,topAt v h.2,by omega,(Option.some.inj on).symm⟩
  contradiction

theorem assigned (on : headKey w i=some k) : marker u w (block u w i)=some (bud w k) := by
  rw [block,on]
  exact markerTop v (topAt v on)

variable (even : u.m%2=0)
include even

theorem freeBound (on : i∈g.axes) (no : headKey w i=none) : i/2<grand u := by
  have real := freeReal v on no
  rw [graph,fullLabels u even,List.mem_range] at real
  have := totalColumns u even
  omega

theorem rootBlock {e : Nat × Nat} (he : e∈graph u) : block u w e.1 = block u w e.2 := by
  have same : e.1/2=e.2/2 := by
    obtain ⟨j,rfl⟩ := PortPivot.aligned even e he
    change 2*j/2=(2*j+1)/2
    omega
  rw [block,block,realGate v he,same]

theorem blockAt (on : i∈g.axes) : block u w i=grand u+k ↔ headKey w i=some k := by
  unfold block
  cases eq : headKey w i with
  | none =>
    have h := freeBound v even on eq
    change i/2=grand u+k ↔ none=some k
    constructor
    · intro ne;omega
    intro bad;contradiction
  | some l => simp

theorem uncovered (on : i∈g.axes) : marker u w (block u w i)=none ↔ headKey w i=none := by
  cases eq : headKey w i with
  | none =>
    have off := freeBound v even on eq
    simp only [block,eq,marker,Nat.not_le_of_gt off,false_and,ite_false]
  | some l => rw [assigned v eq];simp


#print axioms headKey_iff
#print axioms together
#print axioms rootBlock
#print axioms freeReal
#print axioms blockAt
end Shell
end PortChart.Exit.Reopen
