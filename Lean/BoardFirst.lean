import SourceSingle
import BoardScope
import ForestFirstBoard
/-! Every genuine first direct augmentation satisfies the strengthened
board premise, including the singleton source cuts. No caller-supplied
old routes, retired old slots or regular minors are required. -/
namespace BoardFirst
open Lean.Grind ParityCode ParityPrice ParityGrowthSolve ParityBridge ParityPad
  ParityDefect ParityCollision ParityLoop ParityInvariant ParityPriceMotion
  ParityBud ParityPriceDigits ParityGrowthLift
  ParityInvariantRequest ParityNonzero ForestLine.Executable BoardOrigin BoardScope
  SinglePortOldSlots
variable {F P : Type} [IntModule P] [LE P] [DecidableLE P] [Field F] [DecidableEq F]
  [DecidableEq P] [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {t : ParityInit.Table Nat F} {z : Result P}
  {i j k : Nat} {B D : List Nat}

theorem tagged (a : ParityEncounter.Pending u sc t z) (hi : i/2 ∈ cuts u t) :
    matrixPrice u t z i = (ParityGrowthEvent.base u sc t.B).h i := by
  obtain ⟨n,s⟩ := enabled u t _ hi
  have real : i ∈ ends (lines u) := by
    have listed : pair (i/2) ∈ lines u := by
      rw [ParityPriceDigits.listed]
      exact List.mem_map_of_mem (List.mem_range.mpr n)
    refine ParityTight.ends_iff.mpr ⟨_,listed,?_⟩
    simp only [pair]; omega
  rw [value u real,ParityPricePlain.depth_value,ite_eq_left hi]
  exact a.2.2.2.form.src i (List.mem_range.mpr n) s

theorem inside (a : ParityEncounter.Pending u sc t z) (nz : t.M i j ≠ 0)
    (h : i/2 = j/2) : sep (ParityGrowthWide.S u) (fun _ => z.time) (cuts u t) i j =
      matrixPrice u t z i + matrixPrice u t z j := by
  have m := ParityPricePlain.internal u sc a.1 i j nz h
  obtain ⟨x,y⟩ := a.1.panel _ _ nz
  have l := a.1.part.mem_iff.mpr (List.mem_append_left _ x)
  have r := a.1.part.mem_iff.mpr (List.mem_append_right _ y)
  have b := (ParityPriceEvent.split u sc a.1 i j nz).2.1
  rw [ParityGrowthWide.sep_eq u _ _ _ l r,internal_sep _ _ _ _ h,
    tagged a m,tagged a (h ▸ m)]
  simp only [ParityGrowthEvent.base,initial,ParityDecode.signed,ite_eq_left x,ite_eq_right b,
    ParityDecode.cost,h]
  grind

theorem wraps (a : ParityEncounter.Pending u sc t z) (m : k ∈ cuts u t) :
    ParityNonzero.edge t.M t.B t.N (2*k) (2*k+1) ∧
      sep (ParityGrowthWide.S u) (fun _ => z.time) (cuts u t) (2*k) (2*k+1) =
        matrixPrice u t z (2*k) + matrixPrice u t z (2*k+1) := by
  have w := (Bool.and_eq_true_iff.mp (List.mem_filter.mp m).2).2
  rcases _root_.of_decide_eq_true w with nz|nz
  · obtain ⟨x,y⟩ := a.1.panel _ _ nz
    exact ⟨.inl ⟨x,y,nz⟩,inside a nz (by omega)⟩
  obtain ⟨x,y⟩ := a.1.panel _ _ nz
  refine ⟨.inr ⟨x,y,nz⟩,?_⟩
  rw [ParityTight.sep_symm,AddCommMonoid.add_comm (matrixPrice u t z (2*k))]
  exact inside a nz (by omega)

variable {c : Collision u B D (Lex P)}
theorem singleton (a : ParityEncounter.Pending u sc t z)
    (p : firstBoard u t z = Proposal.extract c) (m : k ∈ c.dual.cs) :
    SourceSingle.One c k (pair k) := by
  have masks : c.dual.S = ParityGrowthWide.S u := (congrArg Proposal.zones p).symm
  have cs : c.dual.cs = cuts u t := (congrArg Proposal.cs p).symm
  have mk := cs ▸ m
  refine ⟨?_,?_,?_,?_⟩
  · rw [ParityPriceDigits.listed]
    exact List.mem_map_of_mem (List.mem_range.mpr (enabled _ _ _ mk).1)
  · intro i h
    rw [masks,ParityGrowthWide.original u _ h]
    simp only [ParityPriceMotion.S,decide_eq_true_eq,pair]
    omega
  · intro i h
    have no : dummy c = [] := by
      have d : c.D = [] := (congrArg Proposal.D p).symm
      have e : c.E = [] := (congrArg Proposal.E p).symm
      have w : c.W = [] := (congrArg Proposal.W p).symm
      have l : c.U = [] := (congrArg Proposal.U p).symm
      simp [dummy,deleted,d,e,w,l]
    rw [no] at h; contradiction
  apply (c.dual.edge _ _).mpr
  have mat : c.M = t.M := (congrArg Proposal.M p).symm
  have bas : B = t.B := (congrArg Proposal.B p).symm
  have non : c.N = t.N := (congrArg Proposal.N p).symm
  have d : c.D = [] := (congrArg Proposal.D p).symm
  have f : c.E = [] := (congrArg Proposal.E p).symm
  have w : c.W = [] := (congrArg Proposal.W p).symm
  have l : c.U = [] := (congrArg Proposal.U p).symm
  have hm : c.dual.h = matrixPrice u t z := (congrArg Proposal.a p).symm
  have q : c.dual.q = fun _ => z.time := (congrArg Proposal.p p).symm
  simp only [mat,bas,non,d,f,w,l,hm,q,masks,cs,List.append_nil]
  exact wraps a mk

theorem scope (a : ParityEncounter.Pending u sc t z)
    (p : firstBoard u t z = Proposal.extract c) : Scope c := by
  have part : (ends (lines u)).Perm (B++c.N) := by
    rw [show c.N = t.N from (congrArg Proposal.N p).symm,
      show B = t.B from (congrArg Proposal.B p).symm]
    exact a.1.part
  have masks : c.dual.S = ParityGrowthWide.S u := (congrArg Proposal.zones p).symm
  have cs : c.dual.cs = cuts u t := (congrArg Proposal.cs p).symm
  constructor
  · intro J m
    have h := ParityInvariantCuts.stored c m
    exact ⟨pair J,(singleton a p h).member,by rw [masks]; simp [pair,ParityGrowthWide.S]⟩
  · intro J m k n _ ne low
    have j := ((c.slots.select _).mp m).1
    rw [cs] at n j
    rw [masks] at low
    have t := low (2*k) (by simp [ParityGrowthWide.S])
    have same := ParityBare.apart (enabled u _ _ n).1 (enabled u _ _ j).1
      (show ParityBare.cut (count u) k (2*k) = true by simp [ParityBare.cut]) t
    exact False.elim (ne same)
  intro J m v
  exact SourceSingle.prior (singleton a p ((c.slots.select _).mp m).1) m part v

theorem concrete (a : ParityEncounter.Pending u sc t z) (diff : ¬ParityRaw.common u z) :
    Concrete u sc (firstBoard u t z) := by
  obtain ⟨B,D,c,p,b,tr⟩ := firstAdmission a diff
  exact introBoard p b tr (scope a p)

#print axioms tagged
#print axioms inside
#print axioms wraps
#print axioms singleton
#print axioms scope
#print axioms concrete

end BoardFirst
