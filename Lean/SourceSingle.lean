import BoardOrigin
/-! A touched singleton source has no old dummy, but it has both the
empty interior and the old self-edge. The latter is necessary to omit
the pivoted endpoint itself after toggling. Derive which endpoint was
used from the odd path lemma rather than assuming it. -/
namespace SourceSingle
open Lean.Grind ParityCode ParityBud ParityBridge ParityCollision ParityPeelPass
  ParitySource ParityInvariantPost ParityInvariantPrice ParityInvariantRequest
  ParityInvariantWitness ParityConnectPad
  SinglePortOldSlots SinglePortLines SinglePortInterior BoardOrigin

variable {F P Q : Type} [Field F] [DecidableEq F]
  [IntModule Q] [LE Q] [LT Q] [DecidableEq Q]
  {u : Input F P} {B B' : List Nat} {z : Collision u B B' Q}
  {J x y i : Nat} {e : Nat × Nat} {xs : List Nat} {S : Nat → Bool}

structure One (z : Collision u B B' Q) (J : Nat) (e : Nat × Nat) : Prop where
  member : e ∈ lines u
  only : ∀ i ∈ ends (lines u), z.dual.S J i = true ↔ i=e.1 ∨ i=e.2
  off : ∀ i ∈ dummy z, z.dual.S J i = false
  self : z.graph.edge e.1 e.2

theorem oddPair (nd : xs.Nodup) (ne : x ≠ y) (odd : pop S xs % 2 = 1)
    (only : ∀ j ∈ xs, S j = true ↔ j=x ∨ j=y) :
    (x ∈ xs ∧ y ∉ xs) ∨ (x ∉ xs ∧ y ∈ xs) := by
  by_cases a : x ∈ xs
  · by_cases b : y ∈ xs
    · have first := List.perm_cons_erase a
      have tail := nd.erase x
      have second := List.perm_cons_erase (nd.mem_erase_iff.mpr ⟨Ne.symm ne,b⟩)
      have empty : pop S ((xs.erase x).erase y) = 0 := by
        apply (ParityTight.zero _).mpr
        intro j m h
        obtain ⟨ny,q⟩ := tail.mem_erase_iff.mp m
        obtain ⟨nx,r⟩ := nd.mem_erase_iff.mp q
        exact ((only j r).mp h).elim nx ny
      rw [pop_perm _ first,pop,pop_perm _ second,pop,empty,
        (only x a).mpr (.inl rfl),(only y b).mpr (.inr rfl)] at odd
      contradiction
    exact .inl ⟨a,b⟩
  by_cases b : y ∈ xs
  · exact .inr ⟨a,b⟩
  have empty : pop S xs = 0 := by
    apply (ParityTight.zero _).mpr
    intro j m h
    rcases (only j m).mp h with rfl|rfl
    · exact a m
    exact b m
  rw [empty] at odd
  contradiction

variable (a : One z J e)
include a
theorem distinct : e.1 ≠ e.2 := by
  obtain ⟨k,rfl⟩ := numbered _ _ a.member
  simp [ParityCode.pair]

theorem first : e.1 ∈ ends (lines u) := ParityTight.ends_iff.mpr ⟨_,a.member,.inl rfl⟩
theorem last : e.2 ∈ ends (lines u) := ParityTight.ends_iff.mpr ⟨_,a.member,.inr rfl⟩

theorem same (t : Line z J) : t.val = e := by
  obtain ⟨m,h⟩ := t.property
  have eq := (a.only _ (ParityTight.ends_iff.mpr ⟨_,m,.inl rfl⟩)).mp h
  obtain ⟨k,hk⟩ := numbered _ _ m
  obtain ⟨j,rfl⟩ := numbered _ _ a.member
  rw [hk] at eq ⊢
  simp only [ParityCode.pair] at eq ⊢
  have : k = j := by omega
  rw [this]

theorem sameLine (v t : Line z J) : v = t :=
  Subtype.ext ((same a v).trans (same a t).symm)

theorem once (m : J ∈ z.new) (part : (ends (lines u)).Perm (B++z.N)) :
    (e.1 ∈ pivot z ∧ e.2 ∉ pivot z) ∨ (e.1 ∉ pivot z ∧ e.2 ∈ pivot z) := by
  have h := ParityCollision.hit z
  have cut := ParitySenderCuts.board h.left h.right h.diff h.saved h.marks z.slots h.listed
  obtain ⟨mem,pos,nz⟩ := (z.slots.select _).mp m
  have odd := cut.cuts.odd J mem pos nz
  have nd := z.split.nodup_iff.mp (ParitySenderPair.ap3 h.left h.right h.diff h.edge h.saved).1
  have live (i) (hi : i ∈ (z.R++z.U)++(z.Z++z.W)) : i ∈ B++z.N ∨ i ∈ dummy z := by
    have right : i ∈ z.Z → i ∈ z.N := fun h => z.slots.labels.enter h
    have left : i ∈ z.R → i ∈ B :=
      fun m => z.slots.labels.old.mem_iff.mpr (List.mem_append_right _ m)
    simp only [List.mem_append,dummy,deleted] at hi ⊢
    grind only
  have only (i) (hi : i ∈ (z.R++z.U)++(z.Z++z.W)) :
      z.dual.S J i = true ↔ i=e.1 ∨ i=e.2 := by
    rcases live i hi with r|d
    · exact a.only _ (part.mem_iff.mpr r)
    have l : i ≠ e.1 := fun eq => noRealDummy z (z.allReal (first a)) (eq ▸ d)
    have r : i ≠ e.2 := fun eq => noRealDummy z (z.allReal (last a)) (eq ▸ d)
    simp [a.off i d,l,r]
  have pair := oddPair nd (distinct a) odd only
  have lp := pathOnReal (z:=z) (z.allReal (first a))
  have rp := pathOnReal (z:=z) (z.allReal (last a))
  have l := noRealDummy z (z.allReal (first a))
  have r := noRealDummy z (z.allReal (last a))
  simp only [List.mem_append,dummy,deleted] at pair l r lp rp
  grind only

theorem prior (m : J ∈ z.new) (part : (ends (lines u)).Perm (B++z.N))
    (v : Endpt (Line z J)) :
    ∃ V₀ V₁, Interior z J V₀ V₁ ∧ Pattern z J v (V₀++V₁) := by
  obtain ⟨mem,pos,_⟩ := (z.slots.select _).mp m
  have hit : (orig v ∈ pivot z ∧ orig (other v) ∉ pivot z) ∨
      (orig v ∉ pivot z ∧ orig (other v) ∈ pivot z) := by
    have q := once a m part
    rcases v with ⟨t,b⟩
    cases b <;> simp [orig,other,same a t] <;> grind only
  have included {vs : List Nat} : ∀ i ∈ dummy z, z.dual.S J i = true → i ∈ vs :=
    fun i h t => False.elim (Bool.false_ne_true ((a.off i h).symm.trans t))
  rcases hit with ⟨p,q⟩|⟨p,q⟩
  · let L := [e.1,e.2]
    have core : ParityConnectPad.Core z.graph L :=
      .pairEdge _ _ a.self (z.atlas.rev _ _ a.self) (distinct a)
    have live : L ⊆ live z := by
      intro i h
      have f := z.allReal (first a)
      have r := z.allReal (last a)
      simp only [L,List.mem_cons,List.not_mem_nil,or_false,List.mem_append,live] at h f r ⊢
      grind only
    have both (w : Endpt (Line z J)) : orig w ∈ L := by
      rcases w with ⟨t,b⟩
      cases b <;> simp [L,orig,same a t]
    let isRow := fun i => decide (i ∈ B++(z.D++z.U))
    obtain ⟨r,c,eq,split⟩ := ParityInvariantTriangle.split isRow L
    have nd : L.Nodup := by simp [L,distinct a]
    refine ⟨r,c,⟨mem,pos,fun i h => of_decide_eq_true (split.1 _ h),?_,?_,
      eq.nodup_iff.mp nd,⟨L,[],core,eq.symm,by simp⟩,included⟩,?_⟩
    · intro i h
      have l := live (eq.mem_iff.mpr (List.mem_append_right _ h))
      exact (List.mem_append.mp l).resolve_left (fun t =>
        Bool.false_ne_true ((split.2 _ h).symm.trans (decide_eq_true t)))
    · intro i h
      rcases List.mem_cons.mp (eq.mem_iff.mpr h) with rfl|tail
      · exact (a.only _ (first a)).mpr (.inl rfl)
      have e' := List.mem_singleton.mp tail
      rw [e']; exact (a.only _ (last a)).mpr (.inr rfl)
    refine ⟨?_,?_,fun j ne => False.elim (ne (sameLine a _ _))⟩
    · simp [diff,mask,SinglePortLines.path,eq.mem_iff.mp (both v),p]
    simp [diff,mask,SinglePortLines.path,eq.mem_iff.mp (both (other v)),q]
  refine ⟨[],[],⟨mem,pos,by simp,by simp,by simp,by simp,
    ⟨[],[],.empty,.refl _,by simp⟩,included⟩,?_,?_,fun j ne => False.elim (ne (sameLine a _ _))⟩
  · simp [diff,mask,SinglePortLines.path,p]
  simp [diff,mask,SinglePortLines.path,q]

#print axioms oddPair
#print axioms distinct
#print axioms first
#print axioms last
#print axioms same
#print axioms sameLine
#print axioms once
#print axioms prior

end SourceSingle
