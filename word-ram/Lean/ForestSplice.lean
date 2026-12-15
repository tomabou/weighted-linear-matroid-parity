import ForestChain

/-!
Contractions in Appendix F §5.  A node contains just its candidates
and local real-line coefficients.  A segment is assembled from nodes
by choosing an exit and an entrance for each traversal.  The two
boundary-edge equations at the ends of a segment, plus the old local
node equations, yield a new node equation.  The new separating
property is *proved*, not taken as input. Both source and normal
common units are allowed.
-/
namespace ForestChain
open Lean.Grind ParityCode ParityPrice ParityPriceRead ParityRoute
variable {X D P : Type} {ls : List D} {σ : D → Int} {A B : D → Prop}
abbrev Foot (ls : List D) (A : D → Prop) (f : D → Int) := Good ls f A f

theorem Good.foot {f : D → Int} (a : Good ls σ A f) : Foot ls A f :=
  ⟨a.live,fun _ ne => ⟨(a.used _ ne).1,(a.used _ ne).2.1,rfl⟩,a.small⟩

structure Node (X : Type) (ls : List D) (A : D → Prop) where
  live : X → Prop
  tag : X → D → Int
  good : ∀ x, live x → Foot ls A (tag x)
  sep : ∀ x y, live x → live y → (∀ i, tag x i = tag y i) → x = y

#print axioms Good.foot

namespace Node
variable (n : Node X ls A)
def Normal (σ : D → Int) := ∀ x, n.live x → Good ls σ A (n.tag x)

def Price [IntModule P] [LE P] (sc : Scalars P) (h : X → Lex P) (z : Lex P) :=
  ∀ x, n.live x → Enc sc (h x - z) (code (n.tag x) ls)

/-- Old positive unit, traversed from its bud to an exit. Reverse
the segment for a negative unit. A single line is allowed. -/
def pass (normal : n.Normal σ) (g z : X) (hg : ¬n.live g) (hz : n.live z) :
    Segment X ls σ A where
  f := ⟨n.live,z,hz,n.tag,normal,n.sep⟩
  b := ⟨fun x => x = g,g,rfl,fun _ => n.tag z,fun _ _ => normal z hz,
    fun _ _ h k _ => h.trans k.symm⟩
  opposed := by rintro _ h rfl; exact hg h
  across := by rintro x _ hx rfl he; exact ⟨n.sep x z hx hz he,rfl⟩

variable [IntModule P] [LE P] {sc : Scalars P} {h : X → Lex P}
theorem passPrice (normal : n.Normal σ) (g z : X) (hg : ¬n.live g) (hz : n.live z)
    (p : n.Price sc h (-h g)) : (n.pass normal g z hg hz).Price sc h := by
  have all : ∀ x, n.live x → Enc sc (h x + h g) (code (n.tag x) ls) := by
    intro x hx
    rw [show h x + h g = h x - -h g by grind]
    exact p _ hx
  refine ⟨all,?_⟩
  change ∀ x, x = g → Enc sc (h x + h z) (code (n.tag z) ls)
  rintro _ rfl
  rw [AddCommMonoid.add_comm]
  exact all z hz
#print axioms passPrice

end Node

namespace Segment
variable (a : Segment X ls σ A)
open Classical in
noncomputable def side (x : X) := if a.f.live x then a.f.tag x else a.b.tag x

theorem left {x : X} (hx : a.f.live x) : a.side x = a.f.tag x := by
  simp only [side,ite_eq_left hx]

theorem right {x : X} (hx : a.b.live x) : a.side x = a.b.tag x := by
  simp only [side,ite_eq_right (show ¬a.f.live x from fun e => a.opposed _ e hx)]

theorem sideGood {x : X} (hx : a.point x) : Good ls σ A (a.side x) := by
  rcases hx with ha|hb
  · rw [a.left ha]; exact a.f.good _ ha
  rw [a.right hb]; exact a.b.good _ hb

/-- Equal exits at the common unit. The first gate is deleted.
Without this deletion the two full-length tags could coincide. -/
noncomputable def close : Node X ls A where
  live x := a.point x ∧ x ≠ a.b.last
  tag := a.side
  good := fun _ hx => (a.sideGood hx.1).foot
  sep := by
    rintro x y ⟨hx|hx,nx⟩ ⟨hy|hy,ny⟩ eq
    · rw [a.left hx,a.left hy] at eq
      exact a.f.sep _ _ hx hy eq
    · rw [a.left hx,a.right hy] at eq
      exact (ny (a.across _ _ hx hy eq).2).elim
    · rw [a.right hx,a.left hy] at eq
      exact (nx (a.across _ _ hy hx (fun i => (eq i).symm)).2).elim
    rw [a.right hx,a.right hy] at eq
    exact a.b.sep _ _ hx hy eq

theorem closeNormal : a.close.Normal σ := fun _ hx => a.sideGood hx.1

variable [IntModule P] [LE P] {sc : Scalars P} {h : X → Lex P}
theorem closePrice (p : a.Price sc h) {r : X}
    (e : h r + h a.b.last = 0) (v : h r + h a.f.last = 0) :
    a.close.Price sc h (h r) := by
  rintro x ⟨hx|hx,_⟩
  · change Enc sc _ (code (a.side x) _)
    rw [a.left hx,show h x - h r = h x + h a.b.last by grind]
    exact p.1 x hx
  change Enc sc _ (code (a.side x) _)
  rw [a.right hx,show h x - h r = h x + h a.f.last by grind]
  exact p.2 x hx
#print axioms left
#print axioms right
#print axioms sideGood
#print axioms closeNormal
#print axioms closePrice

end Segment

namespace Node
variable (n : Node X ls A) (a : Segment X ls σ B)
  (ab : Apart A B) (dis : Apart n.live a.point)
  (c d : X) (hc : n.live c) (hd : n.live d) (cd : c ≠ d)

open Classical in
noncomputable def forkTag (x : X) (i : D) :=
  if n.live x then n.tag x i
  else if a.f.live x then n.tag c i + a.f.tag x i
  else n.tag d i + a.b.tag x i

theorem middle {x : X} (hx : n.live x) (i : D) :
    n.forkTag a c d x i = n.tag x i := by
  simp only [forkTag,ite_eq_left hx]

include dis in
theorem forward {x : X} (hx : a.f.live x) (i : D) :
    n.forkTag a c d x i = n.tag c i + a.f.tag x i := by
  have ne : ¬n.live x := fun e => dis _ e (.inl hx)
  simp only [forkTag,ite_eq_right ne,ite_eq_left hx]

include dis in
theorem backward {x : X} (hx : a.b.live x) (i : D) :
    n.forkTag a c d x i = n.tag d i + a.b.tag x i := by
  have ne : ¬n.live x := fun e => dis _ e (.inr hx)
  have nf : ¬a.f.live x := fun e => a.opposed x e hx
  simp only [forkTag,ite_eq_right ne,ite_eq_right nf]

theorem together {f g : D → Int} (hf : Foot ls A f) (hg : Good ls σ B g)
    (ab : Apart A B) : Foot ls (fun i => A i ∨ B i) (fun i => f i + g i) := by
  have h : Good ls (fun i => f i + g i) A f := by
    refine ⟨hf.live,?_,hf.small⟩
    intro i ne
    have v := hf.used _ ne
    exact ⟨v.1,v.2.1,by rw [hg.off ab.flip v.1,Int.add_zero]⟩
  have k : Good ls (fun i => f i + g i) B g := by
    refine ⟨hg.live,?_,hg.small⟩
    intro i ne
    have v := hg.used _ ne
    exact ⟨v.1,v.2.1,by rw [hf.off ab v.1,Int.zero_add]⟩
  exact h.join k ab (fun _ e => e)

include ab in
theorem longer {x y : X} (hx : n.live x) (hy : n.live y) {g : D → Int}
    (hg : Good ls σ B g) (eq : ∀ i, n.tag x i = n.tag y i + g i) : False := by
  obtain ⟨i,hi⟩ := hg.live
  have bi := (hg.used _ hi).1
  have e := eq i
  rw [(n.good x hx).off ab bi,(n.good y hy).off ab bi,Int.zero_add] at e
  exact hi e.symm

include ab hc hd cd in
theorem different {x y : X} (hx : a.f.live x) (hy : a.b.live y)
    (eq : ∀ i, n.tag c i + a.f.tag x i = n.tag d i + a.b.tag y i) : False := by
  apply cd
  apply n.sep _ _ hc hd
  intro i
  by_cases ai : A i
  · have e := eq i
    rw [(a.f.good x hx).off ab.flip ai,(a.b.good y hy).off ab.flip ai] at e
    omega
  rw [(n.good c hc).zero ai,(n.good d hd).zero ai]

/-- Distinct exits at the common unit. The common candidates survive.
Source markers may have both signs, so a common sign on this unit
is neither assumed nor needed. -/
noncomputable def fork (ab : Apart A B) (dis : Apart n.live a.point)
    (c d : X) (hc : n.live c) (hd : n.live d) (cd : c ≠ d) :
    Node X ls (fun i => A i ∨ B i) where
  live x := n.live x ∨ a.point x
  tag := n.forkTag a c d
  good := by
    rintro x (hx|hx|hx)
    · rw [funext (n.middle a c d hx)]
      exact (n.good _ hx).weaken (fun _ e => .inl e)
    · rw [funext (n.forward a dis c d hx)]
      exact together (n.good _ hc) (a.f.good _ hx) ab
    rw [funext (n.backward a dis c d hx)]
    exact together (n.good _ hd) (a.b.good _ hx) ab
  sep := by
    rintro x y (hx|hx|hx) (hy|hy|hy) eq
    · simp only [n.middle a c d hx,n.middle a c d hy] at eq
      exact n.sep _ _ hx hy eq
    · simp only [n.middle a c d hx,n.forward a dis c d hy] at eq
      exact (n.longer ab hx hc (a.f.good _ hy) eq).elim
    · simp only [n.middle a c d hx,n.backward a dis c d hy] at eq
      exact (n.longer ab hx hd (a.b.good _ hy) eq).elim
    · simp only [n.forward a dis c d hx,n.middle a c d hy] at eq
      exact (n.longer ab hy hc (a.f.good _ hx) (fun i => (eq i).symm)).elim
    · simp only [n.forward a dis c d hx,n.forward a dis c d hy] at eq
      exact a.f.sep _ _ hx hy (fun i => by have := eq i; omega)
    · simp only [n.forward a dis c d hx,n.backward a dis c d hy] at eq
      exact (n.different a ab c d hc hd cd hx hy eq).elim
    · simp only [n.backward a dis c d hx,n.middle a c d hy] at eq
      exact (n.longer ab hy hd (a.b.good _ hx) (fun i => (eq i).symm)).elim
    · simp only [n.backward a dis c d hx,n.forward a dis c d hy] at eq
      exact (n.different a ab c d hc hd cd hy hx (fun i => (eq i).symm)).elim
    simp only [n.backward a dis c d hx,n.backward a dis c d hy] at eq
    exact a.b.sep _ _ hx hy (fun i => by have := eq i; omega)

theorem forkNormal (norm : n.Normal σ) :
    (n.fork a ab dis c d hc hd cd).Normal σ := by
  rintro x (hx|hx|hx)
  · change Good _ _ _ (n.forkTag a c d x)
    rw [funext (n.middle a c d hx)]
    exact (norm _ hx).weaken (fun _ h => .inl h)
  · change Good _ _ _ (n.forkTag a c d x)
    rw [funext (n.forward a dis c d hx)]
    exact (norm _ hc).join (a.f.good _ hx) ab (fun _ h => h)
  change Good _ _ _ (n.forkTag a c d x)
  rw [funext (n.backward a dis c d hx)]
  exact (norm _ hd).join (a.b.good _ hx) ab (fun _ h => h)

variable [IntModule P] [LE P] {sc : Scalars P} {h : X → Lex P} {z : Lex P}
theorem forkPrice (nprice : n.Price sc h z) (p : a.Price sc h)
    (ec : h c + h a.b.last = 0) (ed : h d + h a.f.last = 0) :
    (n.fork a ab dis c d hc hd cd).Price sc h z := by
  rintro x (hx|hx|hx)
  · change Enc sc _ (code (n.forkTag a c d x) _)
    rw [funext (n.middle a c d hx)]
    exact nprice _ hx
  · change Enc sc _ (code (n.forkTag a c d x) _)
    rw [ParityChain.code_add _ _ (n.tag c) (a.f.tag x) (fun i _ => n.forward a dis c d hx i)]
    have sum := ParityPriceRead.add sc (nprice c hc) (p.1 x hx)
    rw [show h c - z + (h x + h a.b.last) = h x - z by grind] at sum
    exact sum
  change Enc sc _ (code (n.forkTag a c d x) _)
  rw [ParityChain.code_add _ _ (n.tag d) (a.b.tag x) (fun i _ => n.backward a dis c d hx i)]
  have sum := ParityPriceRead.add sc (nprice d hd) (p.2 x hx)
  rw [show h d - z + (h x + h a.f.last) = h x - z by grind] at sum
  exact sum
#print axioms middle
#print axioms forward
#print axioms backward
#print axioms together
#print axioms longer
#print axioms different
#print axioms forkNormal
#print axioms forkPrice

end Node
end ForestChain
