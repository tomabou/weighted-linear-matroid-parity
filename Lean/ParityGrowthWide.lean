import ParityGrowthEvent

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
The fresh dummy tip of each singleton source cut must already be
included in the total cut predicate when applying post-collision
lemmas. It is not in the active panel, and does not send. The
height of the tip is evaluated with this extended predicate.
-/
namespace ParityGrowthWide
open Lean.Grind ParityCode ParityPrice ParityGuard ParityGrowth ParityGrowthRun
  ParityPriceEvent ParityCollision ParityBud ParityUnits
  ParitySenderTrack ParitySenderPair ParitySenderScan
  ParityPriceDigits ParityProgressWitness ParityShieldPort

variable {F P : Type} (u : Input F P)

def S (k x : Nat) := decide (x/2=k ∨ x=2*count u+2*k)
def block (x : Nat) := if x < 2*count u then x/2 else x/2 - count u

theorem place {k x : Nat} (hk : k < count u) (hx : S u k x = true) : block u x = k := by
  simp only [S,decide_eq_true_eq,block] at *
  split <;> omega

theorem outside (x : Nat) (hx : x ∈ ends (lines u)) : block u x = x/2 := by
  have := axis u x hx
  exact if_pos (by omega)

theorem original (x : Nat) (hx : x ∈ ends (lines u)) (k : Nat) :
    S u k x = ParityPriceMotion.S k x := by
  have := axis u x hx
  simp [S,ParityPriceMotion.S,show x ≠ 2*count u+2*k by omega]

variable [IntModule P] [LE P] [DecidableLE P] [LT P]
  [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  [Field F] [DecidableEq F] (sc : Scalars P) {t : ParityInit.Table Nat F}
  {δ : Lex P} (e : Event u sc t δ) (v : Valid u sc t)

omit [LT P] [Field F] [DecidableEq F] [Std.IsLinearOrder P] [Std.LawfulOrderLT P]
  [OrderedAdd P] [DecidableLE P] [LE P] in
theorem sep_eq (δ : Lex P) (i j : Nat) (hi : i ∈ ends (lines u)) (hj : j ∈ ends (lines u))
    (cs : List Nat) :
    sep (S u) (fun _ => δ) cs i j = sep ParityPriceMotion.S (fun _ => δ) cs i j := by
  induction cs with
  | nil => rfl
  | cons k ks ih => rw [sep,sep,ih,original u i hi,original u j hj]

omit [LT P] [Field F] [DecidableEq F] [Std.IsLinearOrder P] [Std.LawfulOrderLT P]
  [OrderedAdd P] [DecidableLE P] [LE P] in
theorem depth_eq (δ : Lex P) (i : Nat) (hi : i ∈ ends (lines u)) (cs : List Nat) :
    depth (S u) (fun _ => δ) cs i = depth ParityPriceMotion.S (fun _ => δ) cs i := by
  induction cs with
  | nil => rfl
  | cons k ks ih => rw [depth,depth,ih,original u i hi]

def wideGraph (t : ParityInit.Table Nat F) (δ : Lex P) : ParityBR.Graph Nat where
  edge := (graph u sc t δ).edge
  pos d := ∃ k ∈ ParityPriceMotion.cuts u t, 0 < δ ∧ d = (fun i => S u k i = true)

include v in
omit [LT P] [DecidableEq F] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem onAxis {i j : Nat}
    (b : ParityNonzero.edge t.M (t.B++([]++[])) (t.N++([]++[])) i j) :
    i ∈ ends (lines u) ∧ j ∈ ends (lines u) := by
  rw [v.part.mem_iff,v.part.mem_iff]
  simp only [ParityNonzero.edge,List.append_nil,List.mem_append] at b ⊢
  grind

def wideDual (e : Event u sc t δ) (v : Valid u sc t) : ParityTight.Dual (wideGraph u sc t δ)
    (ParityNonzero.edge t.M (t.B++([]++[])) (t.N++([]++[]))) Nat (Lex P) where
  h := prices u sc t δ
  S := S u
  q := fun _ => δ
  cs := ParityPriceMotion.cuts u t
  nonneg := (dual u sc e).nonneg
  feasible := by
    intro i j he
    obtain ⟨hi,hj⟩ := onAxis u sc v he
    rw [sep_eq u _ _ _ hi hj]
    exact (ParityGrowthEvent.widen u sc e).feasible i j he
  edge := by
    intro i j
    change (graph u sc t δ).edge i j ↔ _
    rw [(ParityGrowthEvent.widen u sc e).edge]
    apply and_congr_right
    intro he
    obtain ⟨hi,hj⟩ := onAxis u sc v he
    rw [sep_eq u _ _ _ hi hj]
    rfl
  pos := fun _ => Iff.rfl

abbrev ordinary (t : ParityInit.Table Nat F) (δ : Lex P) :=
  frame u t.B (ParityGrowthEvent.price u sc t.B δ) ParityGrowth.start

def wideFrame (t : ParityInit.Table Nat F) (δ : Lex P) : Frame Nat Nat (Lex P) :=
  { ordinary u sc t δ with
    block := block u
    h := height (S u) (ParityPriceMotion.cuts u t) (prices u sc t δ) (fun _ => δ) }

include e in
omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem same {x : Nat} (sx : (wideFrame u sc t δ).role x = .plus) :
    (wideFrame u sc t δ).block x = x/2 ∧ (wideFrame u sc t δ).h x = (ordinary u sc t δ).h x := by
  have hx := live u t.B (ParityGrowthEvent.price u sc t.B δ) ParityGrowth.start x sx
  refine ⟨outside u _ hx,?_⟩
  change height (S u) _ _ _ x = _
  rw [height,depth_eq u _ _ hx]
  exact e.speed x

noncomputable def narrow (e : Event u sc t δ) := ParityGrowthEvent.first u sc e

noncomputable def wideUnits (e : Event u sc t δ) : Units (wideFrame u sc t δ) Nat where
  ls := (narrow u sc e).units.ls
  owner := (narrow u sc e).units.owner
  depth := (narrow u sc e).units.depth
  value := (narrow u sc e).units.value
  prev := fun _ => none
  unit := (narrow u sc e).units.unit
  privateLine := (narrow u sc e).units.privateLine
  origin := (narrow u sc e).units.origin
  parent := by simp
  ready := by
    intro x sx
    obtain ⟨bx,hx⟩ := same u sc e sx
    rw [bx,hx]
    exact (narrow u sc e).units.ready x sx

noncomputable def wideAtlas (e : Event u sc t δ) :
    Atlas (wideUnits u sc e) (wideGraph u sc t δ) where
  J x := [x]
  I _ := []
  gate _ := 0
  rev := (narrow u sc e).atlas.rev
  shift := (narrow u sc e).atlas.shift
  tight := by
    rintro i j ⟨ne,si,sj⟩ edge
    obtain ⟨bi,hi⟩ := same u sc e si
    obtain ⟨bj,hj⟩ := same u sc e sj
    unfold Outside at ne
    rw [bi,bj] at ne
    rw [hi,hj]
    exact (narrow u sc e).atlas.tight i j ⟨ne,si,sj⟩ edge
  output := by
    intro v sv
    exact ⟨List.mem_cons_self,by
      intro i hi
      obtain rfl := List.mem_singleton.mp hi
      exact ⟨rfl,fun _ _ _ => sv⟩⟩
  input := by intro _ _ _ e; contradiction
  listed := by intro _ _ _ e; contradiction

noncomputable def first (e : Event u sc t δ) (v : Valid u sc t) : ParityExplore.Panel F (Lex P) where
  B := t.B
  N := t.N
  D := []
  E := []
  U := []
  W := []
  M := t.M
  K := fun _ _ => 0
  g := wideFrame u sc t δ
  units := wideUnits u sc e
  graph := wideGraph u sc t δ
  atlas := wideAtlas u sc e
  dual := wideDual u sc e v
  pts := pts u


omit [IntModule P] [LE P] [DecidableLE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem confinement (k : Nat) (hk : k ∈ ParityPriceMotion.cuts u t)
    (i j : Nat) (hi : S u k i = true) (hj : S u k j = true) :
    block u i = block u j :=
  let lt := (ParityPriceMotion.enabled u t k hk).1
  (place u lt hi).trans (place u lt hj).symm

theorem first_valid : ParityExplore.Valid u (first u sc e v) := by
  have old := ParityGrowthEvent.first_valid u sc e v
  refine ⟨v.part,old.nd,old.support,old.live,rfl,confinement u,?_,?_,?_,v.rep⟩
  · constructor
    · rintro d ⟨k,hk,_,rfl⟩
      exact confinement u k hk
    · intro x _
      exact onePort [x] x List.mem_cons_self (fun _ _ _ _ hi _ => List.mem_singleton.mp hi)
    · intro _ _ _ no; contradiction
  · exact ⟨fun _ _ x _ => oddOne _ x,by intro _ _ _ _ _ no; contradiction⟩
  · refine ⟨old.real.nd,?_,fun x sx _ => old.real.rootLine x sx rfl,?_⟩
    · intro b hb
      have h₁ := ParityNo.fst_mem_ends _ _ hb
      have h₂ : b.2 ∈ ends (lines u) := ParityTight.ends_iff.mpr ⟨b,hb,Or.inr rfl⟩
      exact (outside u b.1 h₁).trans ((ParityPriceMotion.real u hb).trans (outside u b.2 h₂).symm)
    · intro _ _ _ no; contradiction

theorem short (x y : Nat) : path (first u sc e v).atlas x y = [x,y] := by rfl

abbrev Direct (u : Input F P) (sc : Scalars P) (t : ParityInit.Table Nat F) (δ : Lex P) :=
  ParityGrowthEvent.Direct u sc t δ

variable [DecidableEq P]

theorem finish (direct : Direct u sc t δ) :
    let p := first u sc e v
    ∃ x y, ParityExplore.meet p = some (x,y) ∧ root p.units x ≠ root p.units y ∧
      path p.atlas x y ⊆ ends (lines u) := by
  let p := first u sc e v
  have val := first_valid u sc e v
  have off := ParityExplore.dis val
  cases m : ParityExplore.meet p with
  | none =>
    obtain ⟨i,j,⟨ne,si,sj⟩,edge⟩ := direct
    have miss := (missed p.atlas p.dual off val.live).mp m
    have a : p.g.role i = .plus := (ParityGrowthEvent.role u sc t.B δ i).trans si
    have b : p.g.role j = .plus := (ParityGrowthEvent.role u sc t.B δ j).trans sj
    have gap : p.g.block i ≠ p.g.block j := by
      change block u i ≠ block u j
      rw [outside u _ (val.live i a),outside u _ (val.live j b)]
      exact ne
    exact False.elim (miss i j ⟨gap,a,b⟩ edge)
  | some xy =>
    obtain ⟨x,y⟩ := xy
    obtain ⟨⟨ne,sx,sy⟩,_,_⟩ := found p.atlas p.dual off m
    refine ⟨x,y,m,ne,?_⟩
    rw [short]
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact val.live _ sx
    · obtain rfl := List.mem_singleton.mp hz
      exact val.live _ sy

#print axioms place
#print axioms outside
#print axioms original
#print axioms sep_eq
#print axioms depth_eq
#print axioms onAxis
#print axioms same
#print axioms confinement
#print axioms first_valid
#print axioms short
#print axioms finish
end ParityGrowthWide
