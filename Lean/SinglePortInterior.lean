import SinglePortLines

/-!
# Construct the old padded interior from BR data
For each touched parent and requested real v, the only route supplied is
the pre-exchange route to the computed anchor z (v or its mate).
Build U by filtering the live old gates, adding exactly the disjoint
proper descendant pairs, and splitting by the actual old panel.
-/
namespace SinglePortInterior
open Lean.Grind ParityCode ParityBud ParityBridge ParityCollision
  ParityInvariantRequest ParityConnectGate ParityPeelPass ParityGateSum
  ParityInvariantWitness ParitySource SinglePortOldSlots SinglePortLines
variable {F P Q : Type} [Field F] [DecidableEq F]
  [IntModule Q] [LE Q] [LT Q] [DecidableEq Q]
  {u : Input F P} {B B' : List Nat} {z : Collision u B B' Q}
  {g : Nat → Gate Nat} {J : Nat} {L : List Nat}
  {v : Endpt (Line z J)} {i : Nat} {p : Gate Nat}

/-- Only pre-pivot data. The last field is BR4 itself; no postcondition,
alternate basis, or determinant on the enlarged or padded set is supplied. -/
structure Route (z : Collision u B B' Q) (g : Nat → Gate Nat) (J : Nat)
    (v : Endpt (Line z J)) (L : List Nat) : Prop where
  distinct : L.Nodup
  inside : ∀ i ∈ L, z.dual.S J i = true
  own : tip (g J) ∈ L
  used : chosen v ∈ L
  whole : ∀ i : Line z J, full (mask L ∘ orig) i
  child : ∀ k ∈ keys z, z.dual.S J (g k).row = true → z.dual.S J (g k).col = true →
    ((g k).row ∈ L ∧ (g k).col ∈ L) ∨
    ((g k).row ∉ L ∧ (g k).col ∉ L ∧ ∀ i ∈ L, ¬ParityPeelPass.inside (g k) i)
  br4 : ParityBR.Unique z.graph (fun i => i ∈ L ∧ i ≠ chosen v)

def miss (z : Collision u B B' Q) (J : Nat) (L : List Nat) (p : Gate Nat) :=
  z.dual.S J p.row && z.dual.S J p.col && decide (p.row ∉ L)

def fill (z : Collision u B B' Q) (g : Nat → Gate Nat) (J : Nat) (L : List Nat) :=
  ((keys z).map g).filter (miss z J L)

def core (v : Endpt (Line z J)) (L : List Nat) :=
  L.filter (fun i => decide (i ≠ chosen v))

def padded (g : Nat → Gate Nat) (v : Endpt (Line z J)) (L : List Nat) :=
  ends (wires (fill z g J L)) ++ core v L

theorem core_mem : i ∈ core v L ↔ i ∈ L ∧ i ≠ chosen v := by
  simp [core]

theorem miss_mem : p ∈ fill z g J L ↔
    (∃ k ∈ keys z, g k = p) ∧
    z.dual.S J p.row = true ∧ z.dual.S J p.col = true ∧ p.row ∉ L := by
  simp [fill,miss,and_assoc]

theorem original_live (x : Endpt (Line z J)) : orig x ∈ live z := by
  have h := real x
  simp only [live,List.mem_append] at h ⊢
  grind only

variable (b : Route z g J v L)
include b in
theorem liveRoute : L ⊆ live z := by
  intro i hi
  by_cases h : i = chosen v
  · rw [h]; exact original_live _
  obtain ⟨m,mat,_⟩ := b.br4
  have edge := ((z.dual.edge _ _).mp (mat.edge i ⟨hi,h⟩)).1
  rcases edge with ex|ex
  · exact List.mem_append_left _ ex.1
  exact List.mem_append_right _ ex.2.1

include b in
theorem unused (hp : p ∈ fill z g J L) :
    p.row ∉ L ∧ p.col ∉ L ∧ ∀ i ∈ L, ¬inside p i := by
  obtain ⟨⟨k,hk,rfl⟩,r,c,n⟩ := miss_mem.mp hp
  exact (b.child _ hk r c).resolve_left (fun h => n h.1)

include b in
theorem inParent (hi : i ∈ padded g v L) : z.dual.S J i = true := by
  rcases List.mem_append.mp hi with h|h
  · obtain ⟨p,hp,e⟩ := (wire _).mp h
    obtain ⟨_,r,c,_⟩ := miss_mem.mp hp
    rcases e with rfl|rfl <;> assumption
  exact b.inside _ (core_mem.mp h).1

variable (a : Prior z g)
include a in
theorem omitted : (ends (wires (fill z g J L))).Nodup ∧
    ends (wires (fill z g J L)) ⊆ dummy z :=
  subsetNames a List.filter_sublist

include a b in
theorem distinct : (padded g v L).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨(omitted (J:=J) (L:=L) a).1,List.filter_sublist.nodup b.distinct,?_⟩
  rintro i hi _ hj rfl
  obtain ⟨p,hp,e⟩ := (wire _).mp hi
  have h := (core_mem.mp hj).1
  rcases e with rfl|rfl
  · exact (unused b hp).1 h
  exact (unused b hp).2.1 h

include a b in
theorem livePadded : padded g v L ⊆ live z := by
  intro i hi
  rcases List.mem_append.mp hi with dummyEnd|kept
  · have h := (omitted (J:=J) (L:=L) a).2 dummyEnd
    simp only [dummy,deleted,live,List.mem_append] at h ⊢
    grind only
  exact liveRoute b (core_mem.mp kept).1

include a b in
theorem includeDummies (hj : J ∈ z.new)
    (hd : i ∈ dummy z) (h : z.dual.S J i = true) : i ∈ padded g v L := by
  have ne : i ≠ chosen v := by
    intro e
    subst i
    exact noRealDummy z (real (anchor (path z J) v)) hd
  by_cases hit : i ∈ L
  · exact List.mem_append_right _ (core_mem.mpr ⟨hit,ne⟩)
  obtain ⟨k,hk,e⟩ := covered a hd
  have pt := ports a hk
  by_cases same : J = k
  · subst k
    apply False.elim
    apply hit
    have left := (side pt).1
    have right := (side pt).2
    have t := b.own
    rcases e with rfl|rfl <;> cases sg : (g J).tipRow <;>
      simp [tip,sg,left,right] at h t ⊢ <;> assumption
  have both := pt.other _ ((z.slots.select _).mp hj).1 same
  have r : z.dual.S J (g k).row = true := by rcases e with rfl|rfl <;> grind
  have c : z.dual.S J (g k).col = true := both.symm.trans r
  have no : (g k).row ∉ L := by
    rcases b.child _ hk r c with some|none
    · rcases e with rfl|rfl <;> grind
    exact none.1
  exact List.mem_append_left _ ((wire _).mpr ⟨_,miss_mem.mpr ⟨⟨k,hk,rfl⟩,r,c,no⟩,e⟩)

include a b in
theorem pad : ParityConnectPad.Padded z.dual (padded g v L) := by
  have lift (p : Gate Nat) (hp : p ∈ fill z g J L) : ∃ k ∈ keys z, g k = p :=
    (miss_mem.mp hp).1
  refine ⟨core v L,fill z g J L,
    .removed b.used b.br4 (fun _ => core_mem),.refl _,(ordered a).filter _,?_,?_,?_,?_,?_⟩
  · intro p hp
    obtain ⟨k,hk,rfl⟩ := lift p hp
    exact onBoard a hk
  · intro p hp
    obtain ⟨k,hk,rfl⟩ := lift p hp
    exact shape (ports a hk)
  · intro p hp
    obtain ⟨k,hk,rfl⟩ := lift p hp
    exact secure a hk
  · intro p hp
    obtain ⟨k,hk,rfl⟩ := lift p hp
    exact dual a hk
  intro p hp i hi
  exact (unused b hp).2.2 i (core_mem.mp hi).1

include a b in
theorem build (hj : J ∈ z.new) :
    ∃ V₀ V₁, (V₀++V₁).Perm (padded g v L) ∧ Interior z J V₀ V₁ := by
  let isRow := fun i => decide (i ∈ B++(z.D++z.U))
  obtain ⟨r,c,eq,split⟩ := ParityInvariantTriangle.split isRow (padded g v L)
  obtain ⟨mem,pos,_⟩ := (z.slots.select _).mp hj
  refine ⟨r,c,eq.symm,mem,pos,?_,?_,?_,eq.nodup_iff.mp (distinct b a),?_,?_⟩
  · intro i hi
    exact of_decide_eq_true (split.1 i hi)
  · intro i hi
    have live := livePadded b a (eq.mem_iff.mpr (List.mem_append_right _ hi))
    exact (List.mem_append.mp live).resolve_left (fun inside =>
      Bool.false_ne_true ((split.2 i hi).symm.trans (decide_eq_true inside)))
  · exact fun _ hi => inParent b (eq.mem_iff.mpr hi)
  · obtain ⟨Z,ps,route,p,other⟩ := pad b a
    exact ⟨Z,ps,route,eq.symm.trans p,other⟩
  exact fun _ hd h => eq.mem_iff.mp (includeDummies b a hj hd h)

#print axioms core_mem
#print axioms miss_mem
#print axioms original_live
#print axioms liveRoute
#print axioms unused
#print axioms inParent
#print axioms omitted
#print axioms distinct
#print axioms livePadded
#print axioms includeDummies
#print axioms pad
#print axioms build
end SinglePortInterior
