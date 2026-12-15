import RebuildBorderShape
/-!
# Bidirectional zero-price pivot on waiting minors
An extension is specified by the old chart's Schur identity and prices,
not by nonsingularity of any transported witness. This permits using the
actual oriented masked copy, rather than a unit-diagonal substitute.
-/
namespace RebuildBorder
open Lean.Grind ParityBud ParityOptimal ParityShieldTerm ParityProgressShape
  ParityConnectGate ParityConverse ParityRank RebuildGeometry
  RebuildMove RebuildLive RebuildGraft RebuildBorderShape
variable {F P : Type} [Field F] [IntModule P]
  {s b : State F P} {k J v i : Nat} {X Y : List Nat}

structure Border (s b : State F P) (k : Nat) extends Ext s b k where
  oldA : ∀ i ∈ s.w.panel, b.p.a i = s.p.a i
  oldQ : ∀ j ∈ s.cs, b.p.q j = s.p.q j
  apart : ∀ j ∈ s.cs, s.w.S j (R s k) = s.w.S j (C s k)
  zero : b.p.q k = 0
  pair : b.p.a (R s k) + b.p.a (C s k) = 0
  nz : b.M (R s k) (C s k) ≠ 0
  sch : ∀ i ∈ s.w.panel, ∀ j ∈ s.w.panel,
    schur b.M (R s k) (C s k) i j = s.M i j
  bt2 : (∀ i ∈ s.w.panel, s.w.S k i = false → b.M i (C s k) = 0) ∨
    (∀ j ∈ s.w.panel, s.w.S k j = false → b.M (R s k) j = 0)

variable (a : Border s b k)
include a

theorem inCut (jm : J ∈ s.w.keys) (low : k ≠ J ∧ Below s.w.S k J) :
    s.w.S J (R s k) = true ∧ s.w.S J (C s k) = true := by
  have r := slotInside (member a.toExt) (embed a.toExt jm) low.1
    (by rw [a.cuts]; exact low.2) (i:=(b.w.t k).1) (.inl rfl)
  rw [a.wires,a.cuts] at r
  exact ⟨r,(same a.toExt J jm).symm.trans r⟩

theorem outCut (jm : J ∈ s.w.keys) (apart : ∀ x, s.w.S k x = true → s.w.S J x = false) :
    s.w.S J (R s k) = false ∧ s.w.S J (C s k) = false := by
  have both := same a.toExt J jm
  have split := (b.w.own _ (member a.toExt) _ (member a.toExt)).mpr rfl
  rw [a.wires,a.cuts] at split
  have l := apart (R s k)
  have r := apart (C s k)
  unfold R C at *
  cases x : s.w.S k (s.w.t k).1 <;> cases y : s.w.S k (s.w.t k).2 <;> grind

theorem fee (vs : List Nat) (sub : vs ⊆ s.w.panel) :
    gap s.w.S s.cs b.p.a b.p.q vs = gap s.w.S s.cs s.p.a s.p.q vs := by
  have pri : price b.p.a vs = price s.p.a vs :=
    congrArg List.sum (List.map_congr_left (fun _ m => a.oldA _ (sub m)))
  have cs (ds : List Nat) (hs : ds ⊆ s.cs) :
      floorCost s.w.S b.p.q ds vs = floorCost s.w.S s.p.q ds vs := by
    induction ds with
    | nil => rfl
    | cons j js ih =>
      rw [floorCost,floorCost,a.oldQ _ (hs List.mem_cons_self),
        ih (fun _ e => hs (List.mem_cons_of_mem _ e))]
  rw [gap,gap,pri,cs _ (fun _ t => t)]

theorem costBig (vs : List Nat) :
    RebuildMove.cost b.w b.cs vs b.p = gap s.w.S (k::s.cs) b.p.a b.p.q vs := by
  rw [RebuildMove.cost,gap,gap,a.cuts,ParityProgressEdit.floor_perm _ _ a.charged]

theorem feeIn (sub : X++Y ⊆ s.w.panel) :
    RebuildMove.cost b.w b.cs ((R s k::X)++(C s k::Y)) b.p =
      RebuildMove.cost s.w s.cs (X++Y) s.p := by
  rw [costBig a,ParityProgressEdit.pair_gap a.apart a.zero a.pair,fee a _ sub]
  rfl

theorem feeOut (sub : X++Y ⊆ s.w.panel) :
    RebuildMove.cost b.w b.cs (X++Y) b.p =
      RebuildMove.cost s.w s.cs (X++Y) s.p := by
  rw [costBig a,ParityProgressEdit.free_zero _ _ _ _ a.zero,fee a _ sub]
  rfl

theorem plus (old : (v::(X++Y)) ⊆ s.w.panel) (jm : J ∈ s.w.keys)
    (low : k ≠ J ∧ Below s.w.S k J) :
    Link s k J v X Y (R s k::X) (C s k::Y) := by
  obtain ⟨r,c⟩ := inCut a jm low
  have x : R s k ∉ v::(X++Y) := fun h => (fresh a.toExt).2.1 (old h)
  have y : C s k ∉ v::(X++Y) := fun h => (fresh a.toExt).2.2 (old h)
  have p : (v::((R s k::X)++(C s k::Y))).Perm (R s k::C s k::v::(X++Y)) :=
    ((ParityProgressEdit.add_pair.cons v).trans (.swap _ _ _)).trans
      ((List.Perm.swap _ _ _).cons _)
  refine ⟨old,?_,?_,?_⟩
  · rw [p.nodup_iff,List.nodup_cons (a:=R s k),List.nodup_cons (a:=C s k)]
    simp [x,y,(fresh a.toExt).1]
  · intro i
    simp only [List.mem_cons]; grind
  · intro i
    simp only [List.mem_cons]; grind

theorem stay (old : (v::(X++Y)) ⊆ s.w.panel) (jm : J ∈ s.w.keys)
    (apart : ∀ x, s.w.S k x = true → s.w.S J x = false) :
    Link s k J v X Y X Y := by
  obtain ⟨r,c⟩ := outCut a jm apart
  exact ⟨old,Iff.rfl,fun i => by grind,fun i => by grind⟩

theorem detIn (sub : X++Y ⊆ s.w.panel) (nd : (X++Y).Nodup) :
    minor b.M (R s k::X) (C s k::Y) ≠ 0 ↔ minor s.M X Y ≠ 0 := by
  obtain ⟨nx,ny,_⟩ := List.nodup_append.mp nd
  have offR : R s k ∉ X := fun m => (fresh a.toExt).2.1 (sub (List.mem_append_left _ m))
  have offC : C s k ∉ Y := fun m => (fresh a.toExt).2.2 (sub (List.mem_append_right _ m))
  have sch : ∀ i ∈ X, ∀ j ∈ Y, schur b.M (R s k) (C s k) i j = s.M i j :=
    fun _ x _ y => a.sch _ (sub (List.mem_append_left _ x)) _ (sub (List.mem_append_right _ y))
  constructor
  · intro d
    have size := Nat.succ.inj (RebuildLive.square d)
    have f := ParityInsert.shrink_free a.nz offC (minor_free _ _ _ d)
    exact free_minor _ _ _ nx ny size (ParityShieldDet.restrict f
      (fun i hi j hj => (sch i hi j hj).symm))
  intro d
  exact free_minor _ _ _ (List.nodup_cons.mpr ⟨offR,nx⟩) (List.nodup_cons.mpr ⟨offC,ny⟩)
    (congrArg Nat.succ (RebuildLive.square d))
    (ParityInsert.enlarge_free a.nz (ParityShieldDet.restrict (minor_free _ _ _ d) sch))

theorem detOut (sub : X++Y ⊆ s.w.panel) (nd : (X++Y).Nodup)
    (outside : ∀ i ∈ X++Y, s.w.S k i = false) :
    minor b.M X Y ≠ 0 ↔ minor s.M X Y ≠ 0 := by
  obtain ⟨nx,ny,_⟩ := List.nodup_append.mp nd
  have eq (i) (hi : i ∈ X) (j) (hj : j ∈ Y) : b.M i j = s.M i j := by
    have x := List.mem_append_left Y hi
    have y := List.mem_append_right X hj
    rw [←a.sch i (sub x) j (sub y), schur,Field.div_eq_mul_inv]
    rcases a.bt2 with r|c
    · rw [r _ (sub x) (outside _ x)]; grind
    · rw [c _ (sub y) (outside _ y)]; grind
  exact ⟨fun d => free_minor _ _ _ nx ny (RebuildLive.square d)
    (ParityShieldDet.restrict (minor_free _ _ _ d) (fun i x j y => (eq i x j y).symm)),
    fun d => free_minor _ _ _ nx ny (RebuildLive.square d)
    (ParityShieldDet.restrict (minor_free _ _ _ d) eq)⟩

#print axioms inCut
#print axioms outCut
#print axioms fee
#print axioms costBig
#print axioms feeIn
#print axioms feeOut
#print axioms plus
#print axioms stay
#print axioms detIn
#print axioms detOut
end RebuildBorder
