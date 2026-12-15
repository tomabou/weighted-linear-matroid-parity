import RebuildDropDual
import RebuildChildren
/-! Concrete normalized birth of one normal gate. The support and
orientation of the union are fixed in unused names; the new prices,
pivot, chart and Schur identities are computed here. -/
namespace RebuildBirth
open Lean.Grind ParityBud ParityConnectGate RebuildGeometry RebuildMove
  RebuildPrices RebuildLive RebuildGraft RebuildGraftDual RebuildBorderShape RebuildBorder
  RebuildDropDual RebuildChildren

variable {F P : Type} {s : State F P} {k i j H : Nat}

structure Seed (s : State F P) (k : Nat) : Prop where
  unused : k ∉ s.cs
  freshR : R s k ∉ s.w.panel
  freshC : C s k ∉ s.w.panel
  split : s.w.S k (R s k) ≠ s.w.S k (C s k)
  others : ∀ j ∈ s.cs, s.w.S j (R s k) = s.w.S j (C s k)
  intact : ∀ j ∈ s.w.keys, s.w.S k (R s j) = s.w.S k (C s j)
  complete : ∀ e ∈ s.w.G, s.w.S k e.1 = s.w.S k e.2
  lam : ∀ j ∈ s.cs, Below s.w.S k j ∨ Below s.w.S j k ∨
    ∀ x, s.w.S k x = true → s.w.S j x = false

variable (h : Seed s k)
include h

theorem apart : R s k ≠ C s k := fun e => h.split (congrArg (s.w.S k) e)

theorem freshLabels :
    (ends s.w.G ++ ends ((k::s.w.keys).map s.w.t)).Nodup := by
  have n : (R s k :: C s k :: s.w.panel).Nodup :=
    List.nodup_cons.mpr ⟨by simp [apart h,h.freshR],List.nodup_cons.mpr ⟨h.freshC,s.w.labels⟩⟩
  have p : (ends s.w.G ++ ends ((k::s.w.keys).map s.w.t)).Perm
      (R s k :: C s k :: s.w.panel) := by
    rw [List.map_cons,show s.w.t k = (R s k,C s k) from rfl,ends]
    exact List.perm_middle.trans (List.perm_middle.cons _)
  exact p.nodup_iff.mpr n

def enlarged : World where
  G := s.w.G
  S := s.w.S
  t := s.w.t
  keys := k::s.w.keys
  unique := List.nodup_cons.mpr ⟨fun m => h.unused (s.keys m),s.w.unique⟩
  labels := freshLabels h
  real := by
    intro j m
    rcases List.mem_cons.mp m with rfl|a
    · exact h.complete
    exact s.w.real _ a
  own := by
    intro l hl j hj
    rcases List.mem_cons.mp hl with rfl|m <;> rcases List.mem_cons.mp hj with rfl|n
    · exact ⟨fun _ => rfl,fun _ => h.split⟩
    · exact ⟨fun e => False.elim (e (h.intact _ n)),
        fun e => False.elim (h.unused (e.symm ▸ s.keys n))⟩
    · exact ⟨fun e => False.elim (e (h.others _ (s.keys m))),
        fun e => False.elim (h.unused (e ▸ s.keys m))⟩
    exact s.w.own _ m _ n

omit h in
def createMatrix [Field F] (s : State F P) (k r g : Nat) :=
  ParityInsert.create (!s.w.S k (R s k)) (s.w.S k) (s.w.S k) s.M r g (R s k) (C s k)

variable [Field F] [IntModule P]

omit h in
def fee (s : State F P) (k r : Nat) := s.p.a r - sep s.w.S s.p.q s.cs r (tip s.w k)

omit h in
def priceAt (s : State F P) (k r i : Nat) :=
  if i = tip s.w k then fee s k r else if i = bud s.w k then -fee s k r else s.p.a i

def born (r g : Nat) : State F P where
  w := enlarged h
  cs := k::s.cs
  M := createMatrix s k r g
  p := ⟨priceAt s k r,fun j => if j = k then 0 else s.p.q j⟩
  nd := List.nodup_cons.mpr ⟨h.unused,s.nd⟩
  keys := by
    intro j m
    rcases List.mem_cons.mp m with rfl|old
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (s.keys old)

variable (r g : Nat)

theorem ext : Ext s (born h r g) k := ⟨rfl,rfl,rfl,.refl _,.refl _⟩

omit [IntModule P] [Field F] in
theorem tips : s.w.S k (tip s.w k) = true ∧ s.w.S k (bud s.w k) = false ∧
    tip s.w k ≠ bud s.w k := by
  obtain ⟨x,y⟩ := sides (w:=enlarged h) (k:=k) List.mem_cons_self
  change s.w.S k (tip s.w k) = true at x
  change s.w.S k (bud s.w k) = false at y
  exact ⟨x,y,fun e => Bool.false_ne_true (y.symm.trans ((congrArg (s.w.S k) e.symm).trans x))⟩

theorem tipPrice : (born h r g).p.a (tip s.w k) = fee s k r := ite_eq_left rfl

theorem budPrice : (born h r g).p.a (bud s.w k) = -fee s k r := by
  change priceAt s k r (bud s.w k) = _
  rw [priceAt,ite_eq_right (tips h).2.2.symm,ite_eq_left rfl]

theorem oldPrice (hi : i ∈ s.w.panel) : (born h r g).p.a i = s.p.a i := by
  obtain ⟨x,y⟩ := oldAway (ext h r g) hi
  unfold R at x; unfold C at y
  change priceAt s k r i = _
  unfold priceAt tip bud
  grind

theorem border : Border s (born h r g) k := by
  refine ⟨ext h r g,fun _ m => oldPrice h r g m,?_,h.others,ite_eq_left rfl,?_,?_,?_,?_⟩
  · intro j hj
    change (if j = k then (0:P) else s.p.q j) = s.p.q j
    rw [ite_eq_right (show j ≠ k from fun e => h.unused (e ▸ hj))]
  · have eq : (born h r g).p.a (tip s.w k) + (born h r g).p.a (bud s.w k) = 0 := by
      rw [tipPrice,budPrice]; grind
    unfold tip bud at eq
    unfold R C
    split at eq
    · exact eq
    rw [AddCommMonoid.add_comm]
    exact eq
  · change createMatrix s k r g (R s k) (C s k) ≠ 0
    unfold createMatrix
    cases s.w.S k (R s k) <;> exact ParityInsert.unit _ _ _ _ _
  · intro x hx y hy
    have ix := (oldAway (ext h r g) hx).1
    have iy := (oldAway (ext h r g) hy).2
    change schur (createMatrix s k r g) (R s k) (C s k) x y = _
    unfold createMatrix
    cases s.w.S k (R s k) <;> exact ParityInsert.recover _ _ _ ix iy
  cases e : s.w.S k (R s k)
  · left
    intro i hi out
    have ix := (oldAway (ext h r g) hi).1
    change createMatrix s k r g i (C s k) = 0
    simp [createMatrix,e,ParityInsert.create,ParityInsert.border,ix,ParityInsert.alpha,out]
  right
  intro j hj out
  have iy := (oldAway (ext h r g) hj).2
  change createMatrix s k r g (R s k) j = 0
  simp [createMatrix,e,ParityInsert.create,ParityInsert.border,iy,ParityInsert.alpha,out]

theorem coherent (old : Coherent s.w s.cs) : Coherent (born h r g).w (born h r g).cs :=
  raiseCoherent (border h r g) old h.lam

theorem nonempty (old : InhabitedKeys s.w) (inside : ∃ i ∈ ends s.w.G, s.w.S k i = true) :
    InhabitedKeys (born h r g).w := by
  intro l m
  rcases List.mem_cons.mp m with rfl|q
  · exact inside
  exact old _ q

#print axioms apart
#print axioms freshLabels
#print axioms ext
#print axioms tips
#print axioms tipPrice
#print axioms budPrice
#print axioms oldPrice
#print axioms border
#print axioms coherent
#print axioms nonempty

end RebuildBirth
