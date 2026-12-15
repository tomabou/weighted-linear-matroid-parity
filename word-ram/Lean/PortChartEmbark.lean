import PortChartStrung
import PortChartFaceFlip

namespace PortChart.Street.Spool
open Lean.Grind ForestChain PortChartRebase ParityRoute ParityCode ParityPrice
  ForestLine.Executable ParityUnits ParitySenderTrack ParityGrowthFork
open ParityPriceRead (Enc)
variable {P : Type} [IntModule P] [LE P] {s : Book P} {sc : Scalars P}
  {u : Units s.g Nat} {c : Cutout} {x y i j k l m n r : Nat} {xs ys : List Nat}
  {h : s.Catalogue sc}

variable {ks : List Nat} {name inv : Nat→Nat} {A : Nat→Prop}
set_option linter.unusedSectionVars false

def Solo (s : Book P) (k d : Nat) := ∀i,s.At k i↔i=d

theorem Parallel.isolated (a : Parallel u r x y xs ys ks) (solo : Solo s k i)
    (left : k∈xs.map s.g.block) (right : k∈ys.map s.g.block) : False := by
  obtain ⟨j,b,js,bs,rfl,rfl,ne,jk,bk⟩ := a.joint k left right
  have eq : j=i := (solo _).mp ⟨pointOn a.left List.mem_cons_self,jk⟩
  exact ne (eq.trans ((solo _).mp ⟨pointOn a.right List.mem_cons_self,bk⟩).symm)

theorem streamSolo (h : s.Catalogue sc) (solo : Solo s k i) (way : Way u r xs x)
    (left : k∈xs.map s.g.block) (o : s.owner l=k) : stream h xs l=word h i l := by
  obtain ⟨j,m,e⟩ := List.mem_map.mp left
  have eq := (solo _).mp ⟨pointOn way m,e⟩
  subst j
  exact exactWord h way m (o.trans e.symm)

theorem Parallel.privateWord (a : Parallel u r x y xs ys ks) (h : s.Catalogue sc)
    (o : Account s ks A name inv) (m : k∈ks) (solo : Solo s k i) :
    let z := (weave h xs ys ks name inv).frame
    z.Agree A (name k) z.total (word h i) := by
  intro z l slot
  have own : s.owner l=k := ((o.slot h m).mp slot).2
  unfold z
  rw [Wheel.Tracks.frame]
  simp only [weaveSum]
  rcases (a.uses _).mp m with p|p
  · rw [streamSolo h solo a.left p own, muted h (by rw [own];exact a.isolated solo p),
      Int.add_zero]
  rw [streamSolo h solo a.right p own, muted h (by rw [own];exact fun z=>a.isolated solo z p),
    Int.zero_add]

theorem Parallel.plain (a : Parallel u r x y xs ys ks) (h : s.Catalogue sc)
    (prev : u.prev=s.prev) (dep : u.depth=s.depth) (o : Account s ks A name inv)
    (m : k∈ks) (solo : Solo s k i) :
    (weave h xs ys ks name inv).frame.Simple A s.sign (name k) := by
  apply (a.law h prev dep o).solid
  intro l slot
  have own : s.owner l=k := ((o.slot h m).mp slot).2
  simp only [weave,own]
  split
  next p => exact muted h (by rw [own];exact a.isolated solo p)
  rfl

structure Embark (sc : Scalars P) (s : Book P) (r : Nat) (c : Cutout) (name host : Nat→Nat)
    (A : Nat→Prop) (z : Wheel) : Prop where
  chart : z.Chart s.ls s.sign A
  total : Enc sc (-(s.g.h r+s.g.h r)) (code z.total s.ls)
  used : ∀k∈c.keys s.g.block,z.use (name k)
  slot : ∀k∈c.keys s.g.block,∀l,z.Slot A (name k) l ↔ A l ∧ s.owner l=k
  pay : ∀k∈c.keys s.g.block,Enc sc (-s.g.h (host k)-s.g.h r) (code (z.side (name k) true) s.ls)
  free : ∀k∈c.keys s.g.block,host k≠s.mouth c → z.Simple A s.sign (name k)
  adapt : ∀k∈c.keys s.g.block,∀f,Good s.ls s.sign (s.Own k) f →
    Good s.ls s.sign (z.Slot A (name k)) f

theorem embark (h : s.Catalogue sc) (prev : u.prev=s.prev) (dep : u.depth=s.depth)
    (f : Fork u x y c) (stem : s.before c=some r) (hit : s.g.h x+s.g.h y=0)
    (bound : small s.sign) (o : Account s (c.keys s.g.block) A name inv)
    (host : Nat→Nat) (orient : ∀k∈c.keys s.g.block,host k≠s.gate k → Solo s k (host k)) :
    ∃z,Embark sc s r c name host A z := by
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
  have total : Enc sc (-(s.g.h r+s.g.h r)) (code v.frame.total s.ls) := by
    rw [ParityChain.code_add _ v.frame.total (stream h (firstArm c)) (stream h (secondArm c))
      (fun l _=>weaveSum h l)]
    rw [show -(s.g.h r+s.g.h r)=(s.g.h x-s.g.h r)+(s.g.h y-s.g.h r) by grind only]
    exact ParityPriceRead.add sc (streamed h prev a.left) (streamed h prev a.right)
  let χ := fun i=>decide (host (inv i)≠s.gate (inv i))
  have pos (k : Nat) (m : k∈c.keys s.g.block) :
      χ (name k)=true ↔ host k≠s.gate k := by simp only [χ,o.back _ m,decide_eq_true_eq]
  have one (k : Nat) (m : k∈c.keys s.g.block) (q : χ (name k)=true) :
      v.frame.Simple A s.sign (name k) := a.plain h prev dep o m (orient _ m ((pos _ m).mp q))
  have adapt (k : Nat) (m : k∈c.keys s.g.block) (f : Nat→Int) (g : Good s.ls s.sign (s.Own k) f) :
      Good s.ls s.sign (v.frame.Slot A (name k)) f := by
    refine ⟨g.live,?_,g.small⟩
    intro i nz
    obtain ⟨e,p,q⟩ := g.used _ nz
    change s.owner i=k at e
    exact ⟨(o.slot h m).mpr ⟨(o.scope _).mpr ⟨p,by rwa [e]⟩,e⟩,p,q⟩
  have chart := law.chart bound origin.key origin.zero
  refine ⟨v.frame.flip χ,chart.flip χ origin (one _ on),total,active,
    fun _ m _=>o.slot (xs:=firstArm c) (ys:=secondArm c) h m,?_,?_,adapt⟩
  · intro k m
    have fee : Enc sc (-s.g.h (s.gate k)-s.g.h r) (code (v.frame.side (name k) true) s.ls) := by
      rw [show v.frame.side _ _= _ from a.side h dep o m]
      split
      next p => exact prefixCost h prev dep a.left p
      next n => exact prefixCost h prev dep a.right (((a.uses _).mp m).resolve_left n)
    simp only [Wheel.flip,Wheel.pivot]
    split
    next q =>
      have solo := orient _ m ((pos _ m).mp q)
      obtain ⟨p,eqD⟩ := (solo (host k)).mpr rfl
      have n : s.prev k≠none := by
        rw [←prev]
        intro no
        have t := (f.chamber m no).2.2
        rw [eq] at t
        contradiction
      obtain ⟨d,pr⟩ := Option.ne_none_iff_exists'.mp n
      have par : s.prev (s.g.block (host k))=some d := by rw [eqD];exact pr
      obtain ⟨g,price⟩ := salute h p par
      rw [eqD] at g
      have no := (h.parent _ _ p par).2.2.2
      rw [eqD] at no
      apply law.polar.reverseFee (active _ m) (adapt _ m _ g)
        (a.privateWord h o m solo) total fee
      rw [show s.g.h (host k)+s.g.h (s.gate k)=s.g.h (host k)-s.g.h d by grind only]
      exact price
    next q =>
      have e : host k=s.gate k := Classical.byContradiction (fun z=>q ((pos _ m).mpr z))
      rw [e]
      exact fee
  intro k m ne
  by_cases q : χ (name k)=true
  · exact (one k m q).flip χ
  have e : host k=s.gate k := Classical.byContradiction (fun z=>q ((pos _ m).mpr z))
  exact (law.polar.simple origin (active _ m)
    (fun w=>ne (e.trans (congrArg s.gate (o.sep m on w))))).flip _

#print axioms Parallel.isolated
#print axioms streamSolo
#print axioms Parallel.privateWord
#print axioms Parallel.plain
#print axioms embark
end PortChart.Street.Spool
