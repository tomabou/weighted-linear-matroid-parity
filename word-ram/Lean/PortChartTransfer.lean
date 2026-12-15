import PortChartWord

/-!
# Replacing the exterior sender by the new physical tip

The two sets of positive masks need not coincide: a mask that
only contains the old sender on this route is irrelevant, and a
new mask containing the whole route is likewise irrelevant.
-/
namespace PortChart.Exit.Transfer
open ParityBR ParityBRUnique
variable {V : Type} {G H : Graph V} {p q : V→Prop} {f m : V→V}

def Quotas (G H : Graph V) (p : V→Prop) (f : V→V) :=
  ∀ C,H.pos C →
    Few (fun i=>p i ∧ C (f i)) ∨ (∀ i,p i→C (f i)) ∨
      (∃ D,G.pos D ∧ ∀ i,p i → (C (f i) ↔ D i))

def via (f m : V→V) (i : V) := f (m (f i))

theorem relay (inv : ∀ i,f (f i)=i) (mapped : ∀ i,p i→q (f i))
    (back : ∀ i,q i→p (f i))
    (arcs : ∀ i,p i→∀ j,p j→i≠j→G.edge i j→H.edge (f i) (f j))
    (check : Quotas G H p f) (M : Match G p m) :
    Match H q (via f m) := by
  have inj : ∀ i j,f i=f j→i=j := fun i j e=>(inv i).symm.trans
    ((congrArg f e).trans (inv j))
  refine ⟨fun _ h=>mapped _ (M.maps _ (back _ h)),?_,?_,?_,?_⟩
  · intro i h
    rw [via,via,inv,M.inv _ (back _ h),inv]
  · intro i h e
    have a := congrArg f e
    rw [via,inv] at a
    exact M.non _ (back _ h) a
  · intro i h
    have b := back i h
    have z := arcs _ b _ (M.maps _ b) (M.non _ b) (M.edge _ b)
    rw [inv] at z
    exact z
  intro C pos i j hi hj
  have x := back i hi.1
  have y := back j hj.1
  have ci : C (f (f i)) := by rw [inv];exact hi.2.1
  have cj : C (f (f j)) := by rw [inv];exact hj.2.1
  rcases check _ pos with few|all|⟨D,hd,e⟩
  · exact inj _ _ (few _ _ ⟨x,ci⟩ ⟨y,cj⟩)
  · exact False.elim (hi.2.2 (all _ (M.maps _ x)))
  exact inj _ _ (M.tight _ hd _ _ ⟨x,(e _ x).mp ci,fun b=>hi.2.2 ((e _ (M.maps _ x)).mpr b)⟩
    ⟨y,(e _ y).mp cj,fun b=>hj.2.2 ((e _ (M.maps _ y)).mpr b)⟩)

theorem transfer (inv : ∀ i,f (f i)=i) (mapped : ∀ i,p i↔q (f i))
    (arcs : ∀ i,p i→∀ j,p j→i≠j→(G.edge i j↔H.edge (f i) (f j)))
    (check : Quotas G H p f) (rev : Quotas H G q f)
    (only : Unique G p) : Unique H q := by
  obtain ⟨m,M,one⟩ := only
  have left := fun i=>(mapped i).mp
  have right : ∀ i,q i→p (f i) := fun i h=>(mapped _).mpr (by rw [inv];exact h)
  refine ⟨_,relay inv left right (fun _ a _ b n=>(arcs _ a _ b n).mp) check M,?_⟩
  intro n N i hi
  have back : Match G p (via f n) := by
    apply relay inv right left _ rev N
    intro a ha b hb ne edge
    apply (arcs _ (right _ ha) _ (right _ hb) (by
      intro eq
      have w := congrArg f eq
      rw [inv,inv] at w
      exact ne w)).mpr
    rwa [inv,inv]
  have eq := congrArg f (one _ back _ (right i hi))
  rw [via,inv,inv] at eq
  exact eq

theorem fixed (arcs : ∀ i,p i→∀ j,p j→i≠j→(G.edge i j↔H.edge i j))
    (new : ∀ C,H.pos C → (∀ i,p i→C i) ∨ ∃ D,G.pos D ∧ ∀ i,p i→(C i↔D i))
    (old : ∀ C,G.pos C → (∀ i,p i→C i) ∨ ∃ D,H.pos D ∧ ∀ i,p i→(C i↔D i))
    (only : Unique G p) : Unique H p :=
  transfer (f:=id) (fun _=>rfl) (fun _=>Iff.rfl) arcs
    (fun C h=>Or.inr (new C h)) (fun C h=>Or.inr (old C h)) only

def twin [DecidableEq V] (r t i : V) := if i=r then t else if i=t then r else i

theorem self [DecidableEq V] (r t i : V) : twin r t (twin r t i)=i := by
  unfold twin
  grind

theorem exchanged [DecidableEq V] {r t w : V} {L : List V} (rOff : r∉L)
    (tOff : t∉L) (mem : w∈L) (i : V) :
    holes (r::L) w i ↔ holes (t::L) w (twin r t i) := by
  unfold holes twin
  simp only [List.mem_cons]
  grind

variable [DecidableEq V] {r t w : V} {L : List V}

omit [DecidableEq V] in
theorem quotaPull {k : V} (same : ∀ i∈L,f i=i) (cover : ∀ C,H.pos C →
    (∀ i,i∈r::L→C (f i)) ∨ (∀i∈L,¬C i) ∨
      (¬C (f r) ∧ ∃ D,G.pos D ∧ ¬D r ∧ ∀i∈L,C i↔D i)) :
    Quotas G H (holes (r::L) k) f := by
  intro C p
  rcases cover C p with full|none|⟨no,D,pd,miss,agree⟩
  · exact .inr (.inl (fun _ h=>full _ h.1))
  · have lonely (i : V) (h : holes (r::L) k i ∧ C (f i)) : i=r := by
      apply (List.mem_cons.mp h.1.1).resolve_right
      intro m
      exact none i m ((same _ m) ▸ h.2)
    exact .inl (fun _ _ h q=>(lonely _ h).trans (lonely _ q).symm)
  refine .inr (.inr ⟨D,pd,?_⟩)
  intro i hi
  rcases List.mem_cons.mp hi.1 with eq|m
  · subst i
    exact iff_of_false no miss
  rw [same i m]
  exact agree i m

theorem image (rOff : r∉L) (tOff : t∉L) (mem : w∈L)
    (preserved : ∀ i∈L,∀ j∈L,G.edge i j ↔ H.edge i j)
    (copyL : ∀ i∈L,G.edge r i ↔ H.edge t i)
    (copyR : ∀ i∈L,G.edge i r ↔ H.edge i t)
    (gone : ∀ C,G.pos C → C r → ∀i∈L,¬C i)
    (old : ∀ C,G.pos C → H.pos C)
    (new : ∀ C,H.pos C → G.pos C ∧ ¬C t)
    (only : Unique G (holes (r::L) w)) : Unique H (holes (t::L) w) := by
  have unchanged (i : V) (mi : i∈L) : twin r t i=i := by
    have nr : i≠r := fun e=>rOff (e ▸ mi)
    have nt : i≠t := fun e=>tOff (e ▸ mi)
    simp [twin,nr,nt]
  have t₁ : twin r t r=t := by simp [twin]
  have t₂ : twin r t t=r := by unfold twin;grind
  apply transfer (self r t) (exchanged rOff tOff mem) _ _ _ only
  · intro i hi j hj ne
    rcases List.mem_cons.mp hi.1 with eq|m
    · subst i
      have n := (List.mem_cons.mp hj.1).resolve_left ne.symm
      rw [t₁,unchanged _ n]
      exact copyL _ n
    rw [unchanged _ m]
    rcases List.mem_cons.mp hj.1 with eq|n
    · subst j
      rw [t₁]
      exact copyR _ m
    rw [unchanged _ n]
    exact preserved _ m _ n
  · apply quotaPull unchanged
    intro C pos
    rw [t₁]
    obtain ⟨m,off⟩ := new C pos
    by_cases q : C r
    · exact .inr (.inl (gone _ m q))
    exact .inr (.inr ⟨off,C,m,q,fun _ _=>Iff.rfl⟩)
  apply quotaPull unchanged
  intro C pos
  rw [t₂]
  by_cases q : C r
  · exact .inr (.inl (gone _ pos q))
  exact .inr (.inr ⟨q,C,old C pos,(new C (old C pos)).2,fun _ _=>Iff.rfl⟩)

#print axioms relay
#print axioms transfer
#print axioms fixed
#print axioms self
#print axioms exchanged
#print axioms quotaPull
#print axioms image
end PortChart.Exit.Transfer
