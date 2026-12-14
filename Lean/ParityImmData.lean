import ParityGrowthTilt
import ParityPriceRise
import ParityGrowthFork

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Actual orientation of an immediate double contact at the end of
the first-collision run. No choice of the parent or deleted end
is required from the caller.
-/
namespace ImmData
open Lean.Grind ParityCode ParityGuard ParityGrowth ParityGrowthSolve
  ParityGrowthFork ParityCollision ParityBud ParityPrice ParityPricePlain

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P]

structure Data (u : Input F P) (t : ParityInit.Table Nat F) (z : Result P)
    (r g a : Nat) : Prop where
  which : (z.x = a ∧ z.y = r) ∨ (z.x = r ∧ z.y = a)
  memR : r ∈ ends (lines u)
  memG : g ∈ ends (lines u)
  memA : a ∈ ends (lines u)
  rg : r ≠ g
  ra : r ≠ a
  ga : g ≠ a
  different : r/2 ≠ g/2
  together : g/2 = a/2
  normal : source t.B (g/2) = false
  gate : z.forest.gate (g/2) = g
  parent : z.forest.parent (g/2) = some r
  sr : (frame u t.B z.h z.forest).role r = .plus
  sg : (frame u t.B z.h z.forest).role g = .minus
  sa : (frame u t.B z.h z.forest).role a = .plus
  same : z.h g = z.h a
  price : z.h a = -z.h r
  links : (graph u t z.h z.time).edge r g ∧ (graph u t z.h z.time).edge r a
  matrix : (r ∈ t.B ∧ g ∈ t.N ∧ a ∈ t.N ∧ t.M r g ≠ 0 ∧ t.M r a ≠ 0) ∨
    (r ∈ t.N ∧ g ∈ t.B ∧ a ∈ t.B ∧ t.M g r ≠ 0 ∧ t.M a r ≠ 0)
  only : ∀ i, (frame u t.B z.h z.forest).role i = .plus → i/2 ≠ g/2 →
    ((graph u t z.h z.time).edge i g ∨ (graph u t z.h z.time).edge i a) → i = r

def child (z : Result P) :=
  if z.forest.parent (z.x/2) = some z.y then z.x else z.y

def parent (z : Result P) :=
  if z.forest.parent (z.x/2) = some z.y then z.y else z.x

def gate (z : Result P) := z.forest.gate (child z / 2)


variable [DecidableEq P] [DecidableLE P]
  [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  (u : Input F P) (sc : Scalars P) {t : ParityInit.Table Nat F} {z : Result P}
  (v : ParityPriceEvent.Valid u sc t) (w : Certificate u sc t z)

include v w in
theorem orient {r a : Nat}
    (which : (z.x = a ∧ z.y = r) ∨ (z.x = r ∧ z.y = a))
    (link : z.forest.parent (a/2) = some r)
    (sa : (frame u t.B z.h z.forest).role a = .plus)
    (ea : (graph u t z.h z.time).edge r a) :
    Data u t z r (z.forest.gate (a/2)) a := by
  let g := z.forest.gate (a/2)
  obtain ⟨hk,hs,eq,eg,sr,lt⟩ := w.law.ok _ _ link
  change g/2 = a/2 at eq
  have na : r/2 ≠ a/2 := by intro e; rw [e] at lt; omega
  have ng : r/2 ≠ g/2 := by rw [eq]; exact na
  have ga : g ≠ a := Ne.symm (((plus u t.B z.h z.forest a).mp sa).2.resolve_left
    (by rw [hs]; decide)).2
  have mg := (live_iff u g).mpr (eq.symm ▸ hk)
  have sg : (frame u t.B z.h z.forest).role g = .minus := by
    simp only [frame,eq,if_pos hk,hs,link]
    simp [g]
  obtain ⟨na',ha⟩ := (crossing u (t:=t) (h:=z.h) (τ:=z.time) na).mp ea
  obtain ⟨ng',hg⟩ := (crossing u (t:=t) (h:=z.h) (τ:=z.time) ng).mp eg
  refine ⟨which,live u _ _ _ _ sr,mg,live u _ _ _ _ sa,by omega,by omega,ga,ng,eq,
    (show source t.B (g/2) = false by rw [eq,hs]),
    (show z.forest.gate (g/2) = g by rw [eq]),
    (show z.forest.parent (g/2) = some r by rw [eq,link]),
    sr,sg,sa,(show z.h g = z.h a by grind),by grind,⟨eg,ea⟩,?_,?_⟩
  · have off := (List.nodup_append.mp (v.part.nodup_iff.mp (ParityPad.nd u))).2.2
    rcases ng' with ⟨br,ng,nz⟩|⟨bg,nr,nz⟩ <;>
      rcases na' with ⟨br',na,nz'⟩|⟨ba,nr',nz'⟩
    · exact .inl ⟨br,ng,na,nz,nz'⟩
    · exact False.elim (off _ br _ nr' rfl)
    · exact False.elim (off _ br' _ nr rfl)
    · exact .inr ⟨nr,bg,ba,nz,nz'⟩
  · intro i si ne e
    apply ParityUnits.unique_senders (ParityGrowthLift.oldUnits u sc w) i r si sr
    change z.h i = z.h r
    rcases e with e|e
    · have tie := ((crossing u (t:=t) (h:=z.h) (τ:=z.time) (j:=g) ne).mp e).2
      grind
    · have gap : i/2 ≠ a/2 := fun h => ne (h.trans eq.symm)
      have tie := ((crossing u (t:=t) (h:=z.h) (τ:=z.time) gap).mp e).2
      grind

include v w in
theorem actual (m : immediate z = true) : Data u t z (parent z) (gate z) (child z) := by
  obtain ⟨⟨_,sx,sy⟩,e,_⟩ := ParitySenderScan.found _ _
    (ParityExplore.dis (ParityGrowthLift.valid u sc v w)) (ParityGrowthLift.meet u sc v w)
  rw [immediate,decide_eq_true_eq] at m
  unfold gate child parent
  by_cases l : z.forest.parent (z.x/2) = some z.y
  · rw [if_pos l,if_pos l]
    exact orient u sc v w (.inl ⟨rfl,rfl⟩) l sx
      ((ParityGrowthLift.panel u sc v w).atlas.rev _ _ e)
  · rw [if_neg l,if_neg l]
    exact orient u sc v w (.inr ⟨rfl,rfl⟩) (m.resolve_left l) sy e

include v w in
theorem exists_data (m : immediate z = true) : ∃ r g a, Data u t z r g a :=
  ⟨_,_,_,actual u sc v w m⟩


variable {r g a : Nat} (out : ParityGrowthSolve.run u sc t = some z)

include w in
theorem original (d : Data u t z r g a) :
    z.h g = (ParityGrowthEvent.base u sc t.B).h g ∧
    z.h a = (ParityGrowthEvent.base u sc t.B).h a := by
  have p := d.parent
  have q := d.gate
  rw [d.together] at p q
  obtain ⟨_,eq,sum,_⟩ := ParityPriceRise.gate u sc w r a d.sa p
  rw [q] at eq sum
  have := d.same
  grind

include v out in
theorem sender {i j : Nat} (ne : i/2 ≠ j/2) (e : (graph u t z.h z.time).edge i j)
    (flat : z.h j = (ParityGrowthEvent.base u sc t.B).h j) :
    (frame u t.B z.h z.forest).role i = .plus := by
  obtain ⟨nz,eq⟩ := (crossing u ne).mp e
  have pos : 0 < (ParityGrowthEvent.base u sc t.B).h i + (ParityGrowthEvent.base u sc t.B).h j := by
    rcases nz with ⟨_,_,n⟩|⟨_,_,n⟩
    · exact ParityPriceRise.slack u sc v i j ne n
    · rw [AddCommMonoid.add_comm]
      exact ParityPriceRise.slack u sc v j i ne.symm n
  have sign := ParityGrowthTilt.drive u sc (ParityGrowthTilt.start u sc t) _ (τ:=0) out i
  cases m : (frame u t.B z.h z.forest).role i <;>
    rw [m,ParityGrowthTilt.pos] at sign <;> grind

/- Even a neutral vertex or an old receiver cannot touch either end
    tightly. Such vertices have not decreased their effective heights. -/
include v w out in
theorem exclusive (d : Data u t z r g a) (i : Nat) (ne : i/2 ≠ g/2)
    (e : (graph u t z.h z.time).edge i g ∨ (graph u t z.h z.time).edge i a) : i = r := by
  refine d.only i ?_ ne e
  obtain ⟨g₀,a₀⟩ := original u sc w d
  rcases e with e|e
  · exact sender u sc v out ne e g₀
  · exact sender u sc v out (fun h => ne (h.trans d.together.symm)) e a₀

include v w out in
theorem leaf (d : Data u t z r g a) (k : Nat) :
    z.forest.parent k ≠ some a ∧ z.forest.parent k ≠ some g := by
  constructor
  · intro p
    obtain ⟨hk,hs,eq,eg,_,lt⟩ := w.law.ok k a p
    have ne : z.forest.gate k / 2 ≠ g/2 := by
      rw [eq,d.together]
      intro q
      rw [q] at lt
      omega
    have e := (ParityGrowthLift.oldAtlas u sc w).rev _ _ eg
    have er := exclusive u sc v w out d _ ne (.inr e)
    have sg : (frame u t.B z.h z.forest).role (z.forest.gate k) = .minus := by
      simp [frame,eq,hk,hs,p]
    rw [er,d.sr] at sg
    contradiction
  · intro p
    have s := (w.law.ok k g p).2.2.2.2.1
    rw [d.sg] at s
    contradiction

#print axioms orient
#print axioms actual
#print axioms exists_data
#print axioms original
#print axioms sender
#print axioms exclusive
#print axioms leaf
end ImmData
