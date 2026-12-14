import ParityGrowthWide
import ParityGrowthSolve
import ParityBare

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Extend all singleton source cuts by their reserved fresh tip without
changing any active price or query. Internal points of a cutoff line
stay together, while each reserved bud remains outside its own cut.
-/
namespace ParityGrowthLift
open Lean.Grind ParityCode ParityGuard ParityUnits ParityGrowth ParityGrowthRun
  ParityPrice ParityPricePlain ParityPriceMotion ParityGrowthSolve ParityCollision
  ParityBud ParitySenderTrack ParitySenderPair ParitySenderScan ParityProgressWitness
  ParityShieldPort ParityGrowthWave

variable {F P : Type} (u : Input F P) [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  (sc : Scalars P) {t : ParityInit.Table Nat F} {z : Result P}
  (v : ParityPriceEvent.Valid u sc t) (w : Certificate u sc t z)

abbrev startFrame (u : Input F P) (t : ParityInit.Table Nat F) (z : Result P) :=
  frame u t.B z.h z.forest

def extendFrame (u : Input F P) (t : ParityInit.Table Nat F) (z : Result P) :=
  { startFrame u t z with block := ParityGrowthWide.block u }

def matrixPrice (t : ParityInit.Table Nat F) (z : Result P) (i : Nat) :=
  z.h i + depth (ParityGrowthWide.S u) (fun _ => z.time) (cuts u t) i

def extendGraph (t : ParityInit.Table Nat F) (z : Result P) : ParityBR.Graph Nat where
  edge := (graph u t z.h z.time).edge
  pos d := ∃ k ∈ cuts u t, 0 < z.time ∧ d = (fun i => ParityGrowthWide.S u k i = true)

omit [LE P] [DecidableLE P] [DecidableEq P] [LT P] [Std.LawfulOrderLT P]
  [Std.IsLinearOrder P] [OrderedAdd P] in
theorem value {i : Nat} (hi : i ∈ pts u) :
    matrixPrice u t z i = physical u t z.h z.time i := by
  rw [matrixPrice,ParityGrowthWide.depth_eq u _ i hi,physical]

def extendDual (v : ParityPriceEvent.Valid u sc t) (w : Certificate u sc t z) :
    ParityTight.Dual (extendGraph u t z)
      (ParityNonzero.edge t.M (t.B++([]++[])) (t.N++([]++[]))) Nat (Lex P) where
  h := matrixPrice u t z
  S := ParityGrowthWide.S u
  q := fun _ => z.time
  cs := cuts u t
  nonneg := fun _ _ => w.nn
  feasible := by
    intro i j he
    obtain ⟨hi,hj⟩ := ParityGrowthWide.onAxis u sc v he
    rw [ParityGrowthWide.sep_eq u _ _ _ hi hj,value u hi,value u hj]
    exact (dual u w.nn w.df).feasible _ _ (by simpa using he)
  edge := by
    intro i j
    change (graph u t z.h z.time).edge i j ↔ _
    rw [(dual u w.nn w.df).edge,List.append_nil,List.append_nil,List.append_nil]
    apply and_congr_right
    intro he
    obtain ⟨hi,hj⟩ := ParityGrowthWide.onAxis u sc (i:=i) (j:=j) v (by simpa using he)
    rw [ParityGrowthWide.sep_eq u _ _ _ hi hj,value u hi,value u hj]
    rfl
  pos := fun _ => Iff.rfl

omit [IntModule P] [LE P] [DecidableLE P] [DecidableEq P] [LT P] [Std.LawfulOrderLT P]
  [Std.IsLinearOrder P] [OrderedAdd P] [Field F] [DecidableEq F] in
theorem saved {i : Nat} (si : (startFrame u t z).role i = .plus) :
    (extendFrame u t z).block i = (startFrame u t z).block i :=
  ParityGrowthWide.outside u i (live u _ _ _ i si)

noncomputable def oldUnits (w : Certificate u sc t z) :=
  units (book u sc w.whole w.form) w.law

noncomputable def oldAtlas (w : Certificate u sc t z) :=
  atlas (book u sc w.whole w.form) w.law

noncomputable def newUnits (w : Certificate u sc t z) : Units (extendFrame u t z) Nat where
  ls := (oldUnits u sc w).ls
  owner := (oldUnits u sc w).owner
  depth := (oldUnits u sc w).depth
  value := (oldUnits u sc w).value
  prev := (oldUnits u sc w).prev
  unit := (oldUnits u sc w).unit
  privateLine := (oldUnits u sc w).privateLine
  origin := (oldUnits u sc w).origin
  parent := by
    intro i j si p
    have eq := saved u (t:=t) (z:=z) si
    rw [eq] at p ⊢
    obtain ⟨sj,lt⟩ := (oldUnits u sc w).parent i j si p
    rw [saved u (t:=t) (z:=z) sj]
    exact ⟨sj,lt⟩
  ready := by
    intro i si
    rw [saved u (t:=t) (z:=z) si]
    exact (oldUnits u sc w).ready i si

noncomputable def newAtlas (w : Certificate u sc t z) :
    Atlas (newUnits u sc w) (extendGraph u t z) where
  J := (oldAtlas u sc w).J
  I := (oldAtlas u sc w).I
  gate := (oldAtlas u sc w).gate
  rev := (oldAtlas u sc w).rev
  shift := (oldAtlas u sc w).shift
  tight := by
    rintro i j ⟨ne,si,sj⟩ edge
    unfold Outside at ne
    rw [saved u (t:=t) (z:=z) si,saved u (t:=t) (z:=z) sj] at ne
    exact (oldAtlas u sc w).tight _ _ ⟨ne,si,sj⟩ edge
  output := by
    intro i si
    refine ⟨List.mem_cons_self,?_⟩
    intro j hj
    have eq : j = i := List.mem_singleton.mp hj
    subst j
    exact ⟨rfl,fun _ _ _ => si⟩
  input := by
    intro i r si p
    have ei := saved u (t:=t) (z:=z) si
    rw [ei] at p ⊢
    obtain ⟨gate,edge,prop⟩ := (oldAtlas u sc w).input i r si p
    refine ⟨gate,edge,?_⟩
    intro j hj
    obtain ⟨eq,off,old⟩ := prop j hj
    have liveI := ((plus u t.B z.h z.forest i).mp si).1
    have liveJ : j ∈ pts u := (live_iff u j).mpr ((show j/2 = i/2 from eq).symm ▸ liveI)
    have ej : (extendFrame u t z).block j = j/2 := ParityGrowthWide.outside u _ liveJ
    rw [ej]
    refine ⟨eq,off,?_⟩
    intro x sx ne edge
    rw [saved u (t:=t) (z:=z) sx] at ne
    exact old _ sx ne edge
  listed := by
    intro i r si p q e
    rw [saved u (t:=t) (z:=z) si] at p e
    exact (oldAtlas u sc w).listed i r si p q e

noncomputable def panel (v : ParityPriceEvent.Valid u sc t) (w : Certificate u sc t z) :
    ParityExplore.Panel F (Lex P) where
  B := t.B
  N := t.N
  D := []
  E := []
  U := []
  W := []
  M := t.M
  K := fun _ _ => 0
  g := extendFrame u t z
  units := newUnits u sc w
  graph := extendGraph u t z
  atlas := newAtlas u sc w
  dual := extendDual u sc v w
  pts := pts u


theorem plain : ParityBare.Plain u (panel u sc v w) :=
  ⟨rfl,rfl,rfl,rfl,nodup u t,rfl,enabled u t⟩

theorem valid : ParityExplore.Valid u (panel u sc v w) := by
  refine ⟨v.part,?_,?_,live u t.B z.h z.forest,?_,ParityGrowthWide.confinement u,?_,?_,?_,v.rep⟩
  · simpa [ParityExplore.axis,ParityExplore.X,ParityExplore.Y,panel]
      using v.part.nodup_iff.mp (ParityPad.nd u)
  · simpa [ParityExplore.X,ParityExplore.Y,panel] using v.panel
  · funext i
    change z.h i = matrixPrice u t z i - depth (ParityGrowthWide.S u) (fun _ => z.time) (cuts u t) i
    rw [matrixPrice]; grind
  · constructor
    · rintro d ⟨k,hk,_,rfl⟩
      exact ParityGrowthWide.confinement u k hk
    · intro x _
      exact onePort [x] x List.mem_cons_self (fun _ _ _ _ hi _ => List.mem_singleton.mp hi)
    · intro i r si p
      change (newUnits u sc w).prev ((extendFrame u t z).block i) = some r at p
      rw [saved u (t:=t) (z:=z) si] at p
      obtain ⟨_,sn,hy,_⟩ := w.law.ok (i/2) r p
      refine ⟨onePort [z.forest.gate (i/2),i] (z.forest.gate (i/2)) List.mem_cons_self ?_,
        Or.inl (fun _ _ h₁ h₂ => (List.mem_singleton.mp h₁).trans (List.mem_singleton.mp h₂).symm)⟩
      rintro d ⟨k,hk,_,rfl⟩ dg
      have own := ParityGrowthWide.place u (enabled u t k hk).1 dg
      have liveI := ((plus u t.B z.h z.forest i).mp si).1
      have g : z.forest.gate (i/2) ∈ pts u :=
        (live_iff u _).mpr (by rw [hy]; exact liveI)
      rw [ParityGrowthWide.outside u _ g,hy] at own
      rw [own] at sn
      exact False.elim (Bool.false_ne_true (sn.symm.trans (enabled u t _ hk).2))
  · exact ⟨fun _ _ i _ => oddOne _ i,fun _ _ i _ _ _ => oddOne _ (z.forest.gate (i/2))⟩
  · have old := ParityGrowth.real (book u sc w.whole w.form) w.law
    refine ⟨old.nd,?_,?_,?_⟩
    · intro b hb
      have h₁ := ParityNo.fst_mem_ends _ _ hb
      have h₂ : b.2 ∈ ends (lines u) := ParityTight.ends_iff.mpr ⟨b,hb,Or.inr rfl⟩
      exact (ParityGrowthWide.outside u b.1 h₁).trans
        ((ParityPriceMotion.real u hb).trans (ParityGrowthWide.outside u b.2 h₂).symm)
    · intro i si p
      change (newUnits u sc w).prev ((extendFrame u t z).block i) = none at p
      rw [saved u (t:=t) (z:=z) si] at p
      exact old.rootLine _ si p
    · intro i r si p
      change (newUnits u sc w).prev ((extendFrame u t z).block i) = some r at p
      rw [saved u (t:=t) (z:=z) si] at p
      exact old.full _ r si p

theorem ledger : let p := panel u sc v w
    ParityInvariantPrice.Ledger u sc (drop P) p.B p.N p.M p.dual.h := by
  refine .display w.ledger (.refl _) (.refl _) ?_
  intro i hi
  exact value u (v.part.symm.subset hi)

def dispatch (g : Frame Nat Nat (Lex P)) (i : Nat) (o : Option Nat) :
    Option (Nat × Nat) := do
  if g.role i ≠ .plus then return ← none
  let j ← o
  if g.block i = g.block j then return ← none
  return (i,j)

theorem query_eq (i : Nat) :
    slot (newAtlas u sc w) (pts u) i = slot (oldAtlas u sc w) (pts u) i := by
  let p := oldUnits u sc w
  let g := startFrame u t z
  let g' := extendFrame u t z
  let f := wanted p ((oldAtlas u sc w).shift - key p i)
  change dispatch g' i ((pts u).find? f) = dispatch g i ((pts u).find? f)
  by_cases hi : g.role i = .plus
  · have sameI : g'.role i = .plus := hi
    have bi : g'.block i = g.block i := saved u (t:=t) (z:=z) hi
    cases a : (pts u).find? f with
    | none => simp [dispatch,hi,sameI]
    | some j =>
      have hj := List.mem_of_find?_eq_some a
      have bj : g'.block j = g.block j := ParityGrowthWide.outside u _ hj
      simp [dispatch,hi,sameI,bi,bj]
  · have sameI : g'.role i ≠ .plus := hi
    simp [dispatch,hi,sameI]

theorem meet : ParityExplore.meet (panel u sc v w) = some (z.x,z.y) := by
  have old := w.hit
  rw [ParityPriceScan.meeting u sc w.whole w.form w.law w.nn w.df] at old
  have eo : ∀ i ∈ t.B, i ∉ t.N := fun _ a b =>
    (List.nodup_append.mp (v.part.nodup_iff.mp (ParityPad.nd u))).2.2 _ a _ b rfl
  have en := ParityExplore.dis (valid u sc v w)
  have check_eq : check (extendDual u sc v w) = check (dual u w.nn w.df) := by
    funext ij
    obtain ⟨i,j⟩ := ij
    apply Bool.eq_iff_iff.mpr
    exact (test (i:=i) (j:=j) (extendDual u sc v w) en).trans (test (i:=i) (j:=j) (dual u w.nn w.df) eo).symm
  change find (newAtlas u sc w) (extendDual u sc v w) (pts u) = _
  rw [find,queries,check_eq,funext (query_eq u sc w)]
  exact old

theorem arm_sub {i x : Nat} {xs : List Nat} (way : Way (newUnits u sc w) i xs x) :
    arm (newAtlas u sc w) i xs ⊆ pts u := by
  induction way with
  | last sx =>
    intro j hj
    have e := List.mem_singleton.mp (show j ∈ [_] from hj)
    subst j
    exact live u t.B z.h z.forest _ sx
  | @next i j js x sj er _ ih =>
    intro y hy
    rw [arm,tail_step] at hy
    rcases List.mem_append.mp hy with left|rest
    · have e : y = i := List.mem_singleton.mp left
      subst y
      exact live u t.B z.h z.forest i ((newUnits u sc w).parent _ _ sj er).1
    rcases List.mem_append.mp rest with gate|later
    · have e : y = z.forest.gate (j/2) := List.mem_singleton.mp gate
      rw [saved u (t:=t) (z:=z) sj] at er
      obtain ⟨hk,_,hy,_⟩ := w.law.ok (j/2) i er
      rw [pts,live_iff,e,hy]
      exact hk
    exact ih later

theorem path_in : path (panel u sc v w).atlas z.x z.y ⊆ ends (lines u) := by
  obtain ⟨⟨_,sx,sy⟩,_,_⟩ := found _ _ (ParityExplore.dis (valid u sc v w)) (meet u sc v w)
  exact List.append_subset.mpr ⟨arm_sub u sc w (generated (newUnits u sc w) sx).2,
    arm_sub u sc w (generated (newUnits u sc w) sy).2⟩

#print axioms value
#print axioms saved
#print axioms plain
#print axioms valid
#print axioms ledger
#print axioms query_eq
#print axioms meet
#print axioms arm_sub
#print axioms path_in
end ParityGrowthLift
