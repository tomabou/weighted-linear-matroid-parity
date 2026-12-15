import PortChartParallel

namespace PortChart.Street.Spool
open Lean.Grind ForestChain PortChartRebase ParityRoute ParityCode ParityPrice
  ForestLine.Executable ParityUnits ParitySenderTrack ParityGrowthFork
open ParityPriceRead (Enc)
variable {P : Type} [IntModule P] [LE P] {s : Book P} {sc : Scalars P}
  {u : Units s.g Nat} {c : Cutout} {x y i j k l m n r : Nat} {xs ys : List Nat}
  {h : s.Catalogue sc}

variable {ks : List Nat} {name inv : Nat→Nat} {A : Nat→Prop}
set_option linter.unusedSectionVars false

noncomputable def weave (h : s.Catalogue sc) (xs ys ks : List Nat) (name inv : Nat→Nat) :
    Wheel.Tracks where
  use := fun D=>∃k∈ks,name k=D
  own := fun l=>name (s.owner l)
  lane := fun D=>decide (inv D∈xs.map s.g.block)
  depth := fun D=>s.depth (inv D)
  lo := fun l=>if s.owner l∈xs.map s.g.block then stream h xs l else stream h ys l
  hi := fun l=>if s.owner l∈xs.map s.g.block then stream h ys l else 0

structure Account (s : Book P) (ks : List Nat) (A : Nat→Prop) (name inv : Nat→Nat) : Prop where
  back : ∀k∈ks, inv (name k)=k
  scope : ∀l, A l ↔ l∈s.ls ∧ s.owner l∈ks

theorem Account.sep (a : Account s ks A name inv) (m : i∈ks) (n : j∈ks)
    (e : name i=name j) : i=j := by
  exact (a.back i m).symm.trans ((congrArg inv e).trans (a.back j n))

theorem Account.slot (a : Account s ks A name inv) (h : s.Catalogue sc) (m : k∈ks) :
    (weave h xs ys ks name inv).frame.Slot A (name k) l ↔ A l ∧ s.owner l=k := by
  constructor
  · intro v
    exact ⟨v.1,a.sep ((a.scope l).mp v.1).2 m v.2⟩
  rintro ⟨p,q⟩
  exact ⟨p,congrArg name q⟩

theorem weaveSum (h : s.Catalogue sc) (l : Nat) :
    (weave h xs ys ks name inv).lo l + (weave h xs ys ks name inv).hi l =
    stream h xs l + stream h ys l := by
  simp only [weave]
  split
  · rfl
  next no =>rw [muted h no,Int.add_zero,Int.zero_add]

theorem Parallel.law (a : Parallel u r x y xs ys ks) (h : s.Catalogue sc)
    (prev : u.prev=s.prev) (dep : u.depth=s.depth) (o : Account s ks A name inv) :
    (weave h xs ys ks name inv).Law s.ls s.sign A := by
  have front (l : Nat) (nz : stream h xs l≠0) : A l ∧ l∈s.ls ∧ stream h xs l=s.sign l := by
    obtain ⟨m,t,v⟩ := streamLaw h prev a.left nz
    exact ⟨(o.scope _).mpr ⟨t,(a.uses _).mpr (.inl m)⟩,t,v⟩
  have rear (l : Nat) (nz : stream h ys l≠0) : A l ∧ l∈s.ls ∧ stream h ys l=s.sign l := by
    obtain ⟨m,t,v⟩ := streamLaw h prev a.right nz
    exact ⟨(o.scope _).mpr ⟨t,(a.uses _).mpr (.inr m)⟩,t,v⟩
  refine ⟨fun l m=>⟨_,((o.scope _).mp m).2,rfl⟩,fun l m=>((o.scope _).mp m).1,?_,?_,?_,?_⟩
  · rintro _ ⟨i,m,rfl⟩ _ ⟨j,n,rfl⟩ lane eq
    simp only [weave,o.back i m,o.back j n] at lane eq
    apply congrArg
    by_cases t : i∈xs.map s.g.block
    · have z : j∈xs.map s.g.block := by simpa [t] using lane
      exact separated a.left t z (by rwa [dep])
    have z : j∉xs.map s.g.block := by simpa [t] using lane
    exact separated a.right (((a.uses _).mp m).resolve_left t)
      (((a.uses _).mp n).resolve_left z) (by rwa [dep])
  · intro l nz
    simp only [weave] at nz ⊢
    split at nz
    next p => rw [ite_eq_left p];exact front _ nz
    next p => rw [ite_eq_right p];exact rear _ nz
  · intro l nz
    simp only [weave] at nz ⊢
    split at nz
    next p => rw [ite_eq_left p];exact rear _ nz
    contradiction
  rintro _ ⟨k,m,rfl⟩
  obtain ⟨l,n,q,v,u⟩ := a.odd h prev m
  exact ⟨l,(o.scope _).mpr ⟨n,by rwa [q]⟩,congrArg name q,by rwa [weaveSum],u⟩

theorem Account.left (o : Account s ks A name inv) (h : s.Catalogue sc)
    (mk : k∈ks) (left : k∈xs.map s.g.block) (mi : s.owner l∈ks) (ne : s.owner l≠k) :
    (weave h xs ys ks name inv).frame.side (name k) true l =
      if s.owner l∈xs.map s.g.block then
        if s.depth (s.owner l)<s.depth k then stream h xs l else stream h ys l
      else 0 := by
  have eq : name (s.owner l)≠name k := fun e=>ne (o.sep mi mk e)
  by_cases p : s.owner l∈xs.map s.g.block <;>
    by_cases d : s.depth (s.owner l)<s.depth k <;>
      simp [-List.mem_map,Wheel.Tracks.frame,weave,Wheel.Tracks.pick,Wheel.Tracks.turn,
        o.back k mk,o.back _ mi,left,p,d,eq]

theorem Account.right (o : Account s ks A name inv) (h : s.Catalogue sc)
    (mk : k∈ks) (right : k∉xs.map s.g.block) (mi : s.owner l∈ks) (ne : s.owner l≠k) :
    (weave h xs ys ks name inv).frame.side (name k) true l =
      if s.owner l∈xs.map s.g.block then stream h ys l else
        if s.depth (s.owner l)<s.depth k then stream h ys l else 0 := by
  have eq : name (s.owner l)≠name k := fun e=>ne (o.sep mi mk e)
  by_cases p : s.owner l∈xs.map s.g.block <;>
    by_cases d : s.depth (s.owner l)<s.depth k <;>
      simp [-List.mem_map,Wheel.Tracks.frame,weave,Wheel.Tracks.pick,Wheel.Tracks.turn,
        o.back k mk,o.back _ mi,right,p,d,eq]

theorem Parallel.side (a : Parallel u r x y xs ys ks) (h : s.Catalogue sc)
    (dep : u.depth=s.depth) (o : Account s ks A name inv) (m : k∈ks) :
    (weave h xs ys ks name inv).frame.side (name k) true =
      if k∈xs.map s.g.block then before s k (stream h xs) else before s k (stream h ys) := by
  funext l
  by_cases e : s.owner l=k
  · by_cases z : k∈xs.map s.g.block <;> simp [-List.mem_map,Wheel.Tracks.frame,weave,e,z,before]
  by_cases t : s.owner l∈ks
  · have late (z : s.owner l∈xs.map s.g.block) (d : ¬s.depth (s.owner l)<s.depth k) :
        stream h ys l=0 := by
      apply muted
      intro y
      exact d (dep ▸ a.low z y m (Ne.symm e))
    by_cases z : k∈xs.map s.g.block
    · rw [ite_eq_left z,o.left h m z t e,before]
      by_cases p : s.owner l∈xs.map s.g.block
      · rw [ite_eq_left p]
        split
        · rfl
        next d => exact late p d
      rw [ite_eq_right p,muted h p]
      simp
    rw [ite_eq_right z,o.right h m z t e,before]
    split
    next p =>
      split
      · rfl
      next d => exact late p d
    rfl
  have l₁ := muted h (xs:=xs) (l:=l) (fun p=>t ((a.uses _).mpr (.inl p)))
  have l₂ := muted h (xs:=ys) (l:=l) (fun p=>t ((a.uses _).mpr (.inr p)))
  by_cases z : k∈xs.map s.g.block <;> simp [-List.mem_map,Wheel.Tracks.frame,weave,z,before,l₁,l₂]

structure Strung (sc : Scalars P) (s : Book P) (r : Nat) (c : Cutout) (name : Nat→Nat)
    (A : Nat→Prop) (z : Wheel) : Prop where
  chart : z.Chart s.ls s.sign A
  total : Enc sc (-(s.g.h r+s.g.h r)) (code z.total s.ls)
  origin : z.Start A s.sign (name (s.g.block c.neck)) true
  used : ∀k∈c.keys s.g.block,z.use (name k)
  slot : ∀k∈c.keys s.g.block,∀l,z.Slot A (name k) l ↔ A l ∧ s.owner l=k
  pay : ∀k∈c.keys s.g.block,Enc sc (-s.g.h (s.gate k) - s.g.h r) (code (z.side (name k) true) s.ls)
  free : ∀k∈c.keys s.g.block,s.gate k≠s.mouth c → z.Simple A s.sign (name k)
  token : ∀i,s.g.role i=.plus → s.g.block i∈c.keys s.g.block →
    ∃f,Good s.ls s.sign (z.Slot A (name (s.g.block i))) f ∧
      Enc sc (s.g.h i+s.g.h (s.gate (s.g.block i))) (code f s.ls)

theorem strung (h : s.Catalogue sc) (prev : u.prev=s.prev) (dep : u.depth=s.depth)
    (f : Fork u x y c) (stem : s.before c=some r) (hit : s.g.h x+s.g.h y=0)
    (bound : small s.sign) (o : Account s (c.keys s.g.block) A name inv) :
    ∃z,Strung sc s r c name A z := by
  have eq : c.parent s.g.block u.prev=some r := by rw [prev];exact stem
  have a := arms f eq
  let v := weave h (firstArm c) (secondArm c) (c.keys s.g.block) name inv
  have law := a.law h prev dep o
  have active : ∀k∈c.keys s.g.block,v.use (name k) := fun _ m=>⟨_,m,rfl⟩
  have root := f.root
  have on := root.2.1
  have origin : v.frame.Start A s.sign (name (s.g.block c.neck)) true := by
    refine ⟨active _ on,?_,by simp⟩
    have p := root.2.2.trans eq
    intro l
    rw [show v.frame.side _ _= _ from a.side h dep o on]
    split
    next m => exact prefixStart h dep a.left m p l
    next n => exact prefixStart h dep a.right (((a.uses _).mp on).resolve_left n) p l
  refine ⟨v.frame,law.chart bound origin.key origin.zero,?_,origin,active,
    fun _ m _=>o.slot h m,?_,?_,?_⟩
  · rw [ParityChain.code_add _ v.frame.total (stream h (firstArm c)) (stream h (secondArm c))
      (fun l _=>weaveSum h l)]
    rw [show -(s.g.h r+s.g.h r)=(s.g.h x-s.g.h r)+(s.g.h y-s.g.h r) by grind only]
    exact ParityPriceRead.add sc (streamed h prev a.left) (streamed h prev a.right)
  · intro k m
    rw [show v.frame.side _ _= _ from a.side h dep o m]
    split
    next p => exact prefixCost h prev dep a.left p
    next n => exact prefixCost h prev dep a.right (((a.uses _).mp m).resolve_left n)
  · intro k m ne
    exact law.polar.simple origin (active _ m) (fun e=>ne (congrArg s.gate (o.sep m on e)))
  intro i si m
  have par : s.prev (s.g.block i)≠none := by
    rw [←prev]
    intro q
    have t := (f.chamber m q).2.2
    rw [eq] at t
    contradiction
  obtain ⟨p,q⟩ := Option.ne_none_iff_exists'.mp par
  obtain ⟨g,d⟩ := salute h si q
  have l := (h.parent _ _ si q).2.2.2
  refine ⟨word h i,⟨g.live,?_,g.small⟩,?_⟩
  · intro l nz
    obtain ⟨eq,a,b⟩ := g.used l nz
    change s.owner l=s.g.block i at eq
    exact ⟨(o.slot h m).mpr ⟨(o.scope _).mpr ⟨a,by rwa [eq]⟩,eq⟩,a,b⟩
  rw [show s.g.h i + s.g.h (s.gate (s.g.block i))=s.g.h i-s.g.h p by grind only]
  exact d

#print axioms Account.sep
#print axioms Account.slot
#print axioms weaveSum
#print axioms Parallel.law
#print axioms Account.left
#print axioms Account.right
#print axioms Parallel.side
#print axioms strung
end PortChart.Street.Spool
