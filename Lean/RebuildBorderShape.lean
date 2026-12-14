import RebuildGraft
/-!
# Adding/removing a dummy pair: exact membership
The names are reserved beforehand in the two total label functions S and t.
Their inactive values are ghost data: no entry of the current chart, energy,
or active slot test uses unused axes. A single structural proof handles
birth and retirement by reading the same extension in either direction.
-/
namespace RebuildBorderShape
open Lean.Grind ParityBud ParityOptimal ParityLayout RebuildGeometry
  RebuildMove RebuildLive RebuildGraft
variable {F P : Type}

structure Ext (s b : State F P) (k : Nat) : Prop where
  real : b.w.G = s.w.G
  cuts : b.w.S = s.w.S
  wires : b.w.t = s.w.t
  keys : b.w.keys.Perm (k::s.w.keys)
  charged : b.cs.Perm (k::s.cs)

def R (s : State F P) (k : Nat) := (s.w.t k).1
def C (s : State F P) (k : Nat) := (s.w.t k).2

def Shape (s : State F P) (J v : Nat) (X Y : List Nat) :=
  Footprint s.w J v (X++Y) ∧
  (∀ j ∈ s.w.keys,
    (R s j ∈ X ↔ s.w.S J (R s j) = true) ∧
    (C s j ∈ Y ↔ s.w.S J (C s j) = true))

variable {s b : State F P} {k J v i : Nat} {X Y X' Y' : List Nat}
  (e : Ext s b k)

include e in
theorem member : k ∈ b.w.keys := e.keys.mem_iff.mpr List.mem_cons_self

include e in
theorem embed : s.w.keys ⊆ b.w.keys :=
  fun _ m => e.keys.mem_iff.mpr (List.mem_cons_of_mem _ m)

include e in
theorem permPanel : b.w.panel.Perm (R s k :: C s k :: s.w.panel) := by
  have p := ends_perm (e.keys.map b.w.t)
  rw [e.wires,List.map_cons,show s.w.t k = (R s k,C s k) from rfl,ends] at p
  unfold World.panel
  rw [e.real,e.wires]
  exact (p.append_left _).trans (List.perm_middle.trans (List.perm_middle.cons _))

include e in
theorem fresh : R s k ≠ C s k ∧ R s k ∉ s.w.panel ∧ C s k ∉ s.w.panel := by
  have n := (permPanel e).nodup_iff.mp b.w.labels
  simpa only [List.mem_cons,_root_.not_or,and_assoc] using
    (show (R s k ∉ C s k :: s.w.panel) ∧ C s k ∉ s.w.panel from
      ⟨(List.nodup_cons.mp n).1,(List.nodup_cons.mp (List.nodup_cons.mp n).2).1⟩)

include e in
theorem oldAway (m : i ∈ s.w.panel) : i ≠ R s k ∧ i ≠ C s k :=
  ⟨fun a => (fresh e).2.1 (a ▸ m),fun a => (fresh e).2.2 (a ▸ m)⟩

include e in
theorem insidePanel (m : i ∈ s.w.panel) : i ∈ b.w.panel :=
  (permPanel e).mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))

include e in
theorem clean (m : i ∈ b.w.panel) (left : i ≠ R s k) (right : i ≠ C s k) : i ∈ s.w.panel :=
  (List.mem_cons.mp ((List.mem_cons.mp ((permPanel e).mem_iff.mp m)).resolve_left left)).resolve_left right

include e in
theorem same (j : Nat) (hj : j ∈ s.w.keys) :
    s.w.S j (R s k) = s.w.S j (C s k) := by
  have n := (List.nodup_cons.mp (e.keys.nodup_iff.mp b.w.unique)).1
  have o := b.w.own j (embed e hj) k (member e)
  rw [e.cuts,e.wires] at o
  exact Classical.byContradiction fun ne => n ((o.mp ne) ▸ hj)

structure Link (s : State F P) (k J v : Nat) (X Y X' Y' : List Nat) : Prop where
  old : (v::(X++Y)) ⊆ s.w.panel
  nd : (v::(X++Y)).Nodup ↔ (v::(X'++Y')).Nodup
  x : ∀ i, i ∈ X' ↔ i ∈ X ∨ (i = R s k ∧ s.w.S J i = true)
  y : ∀ i, i ∈ Y' ↔ i ∈ Y ∨ (i = C s k ∧ s.w.S J i = true)

variable (p : Link s k J v X Y X' Y')
include p in
theorem memAll (i : Nat) : i ∈ X'++Y' ↔
    i ∈ X++Y ∨ (slot s.w k i ∧ s.w.S J i = true) := by
  rw [List.mem_append,p.x,p.y,List.mem_append]
  unfold slot R C
  grind only

include p e in
theorem memOld (m : i ∈ s.w.panel) :
    (i ∈ X' ↔ i ∈ X) ∧ (i ∈ Y' ↔ i ∈ Y) ∧
    (i ∈ v::(X'++Y') ↔ i ∈ v::(X++Y)) ∧ (i ∈ X'++Y' ↔ i ∈ X++Y) := by
  obtain ⟨r,c⟩ := oldAway e m
  simp only [List.mem_cons,List.mem_append,p.x,p.y,r,c,false_and,or_false,and_self]

include p e in
theorem forward (a : Shape s J v X Y) : Shape b J v X' Y' := by
  obtain ⟨f,slots⟩ := a
  have real (i) (m : i ∈ ends s.w.G) := (memOld e p (List.mem_append_left _ m)).2.2.1
  refine ⟨⟨embed e f.parent,e.real.symm ▸ f.vertex,p.nd.mp f.nd,?_,?_,?_,?_⟩,?_⟩
  · intro i m
    rcases (memAll p i).mp m with old|⟨point,_⟩
    · exact insidePanel e (f.panel old)
    apply List.mem_append_right
    apply slotEnd (member e)
    rwa [slot,e.wires]
  · intro i m
    rw [e.cuts]
    rcases List.mem_cons.mp m with rfl|c
    · exact f.inside _ List.mem_cons_self
    rcases (memAll p i).mp c with old|now
    · exact f.inside _ (List.mem_cons_of_mem _ old)
    exact now.2
  · intro pair h
    rw [e.real] at h
    rw [real _ (ParityTight.ends_iff.mpr ⟨_,h,.inl rfl⟩),
      real _ (ParityTight.ends_iff.mpr ⟨_,h,.inr rfl⟩),f.complete _ h]
  · intro j m i axis
    rw [slot,e.wires] at axis
    rw [e.cuts]
    rcases List.mem_cons.mp (e.keys.mem_iff.mp m) with rfl|old
    · rw [memAll p]
      exact ⟨fun t => t.elim (fun hit => f.inside _ (List.mem_cons_of_mem _ hit)) And.right,
        fun hit => .inr ⟨axis,hit⟩⟩
    have member : i ∈ s.w.panel := List.mem_append_right _ (slotEnd old axis)
    exact (memOld e p member).2.2.2.trans (f.stored j old i axis)
  intro j m
  unfold R C
  rw [e.wires,e.cuts]
  rcases List.mem_cons.mp (e.keys.mem_iff.mp m) with rfl|old
  · rw [p.x,p.y]
    unfold R C
    exact ⟨⟨fun h => h.elim (fun x => f.inside _ (by simp [x])) And.right,fun h => .inr ⟨rfl,h⟩⟩,
           ⟨fun h => h.elim (fun y => f.inside _ (by simp [y])) And.right,fun h => .inr ⟨rfl,h⟩⟩⟩
  obtain ⟨x,y⟩ := slots j old
  have r := memOld e p (List.mem_append_right _ (slotEnd (w:=s.w) old (.inl rfl)))
  have c := memOld e p (List.mem_append_right _ (slotEnd (w:=s.w) old (.inr rfl)))
  exact ⟨r.1.trans x,c.2.1.trans y⟩

include p e in
theorem backward (oldJ : J ∈ s.w.keys) (a : Shape b J v X' Y') : Shape s J v X Y := by
  obtain ⟨f,slots⟩ := a
  have real (i) (m : i ∈ ends s.w.G) := (memOld e p (List.mem_append_left _ m)).2.2.1
  refine ⟨⟨oldJ,by rw [←e.real]; exact f.vertex,p.nd.mpr f.nd,
    fun _ m => p.old (List.mem_cons_of_mem _ m),?_,?_,?_⟩,?_⟩
  · intro i m
    rw [←e.cuts]
    exact f.inside _ ((memOld e p (p.old m)).2.2.1.mpr m)
  · intro pair h
    rw [←real _ (ParityTight.ends_iff.mpr ⟨_,h,.inl rfl⟩),
      ←real _ (ParityTight.ends_iff.mpr ⟨_,h,.inr rfl⟩)]
    exact f.complete _ (by rw [e.real]; exact h)
  · intro j m i axis
    have l : i ∈ s.w.panel := List.mem_append_right _ (slotEnd m axis)
    rw [← (memOld e p l).2.2.2,←e.cuts]
    exact f.stored _ (embed e m) _ (by rw [slot,e.wires]; exact axis)
  intro j m
  have a := slots _ (embed e m)
  unfold R C at a
  rw [e.wires,e.cuts] at a
  have r := memOld e p (List.mem_append_right _ (slotEnd (w:=s.w) m (.inl rfl)))
  have c := memOld e p (List.mem_append_right _ (slotEnd (w:=s.w) m (.inr rfl)))
  exact ⟨r.1.symm.trans a.1,c.2.1.symm.trans a.2⟩

#print axioms member
#print axioms embed
#print axioms permPanel
#print axioms fresh
#print axioms oldAway
#print axioms insidePanel
#print axioms clean
#print axioms same
#print axioms memAll
#print axioms memOld
#print axioms forward
#print axioms backward
end RebuildBorderShape
