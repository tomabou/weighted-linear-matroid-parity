import Renew
import RawStep
import ExactHit

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Index the refreshed table by the actual state of the first search.
The validity proof is only for specification. The executable operation
is RawStep.chain. -/
namespace PickStep
open Lean.Grind ParityCode ParityPrice ParityGrowthSolve ParityBud
  ParityCollision ImmReady ImmBuild ParityGuard ParityDial ParityExplore
  ParityEncounter ParityGrowthFork
variable {F P : Type} (u : Input F P) [Field F] [IntModule P] [LE P] [DecidableEq F]
  [DecidableLE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  [DecidableEq P] (sc : Scalars P)
  {t : ParityInit.Table Nat F} {z : Result P} (h : Pending u sc t z)
  (m : immediate z = true) (y : ImmRun.Move F P)

structure Hit (p : Panel F (Lex P)) (i j : Nat) : Prop where
  valid : Valid u p
  basis : p.B = t.B
  rest : p.N = t.N
  rowSlot : p.D = [row u t (ImmData.parent z)]
  colSlot : p.E = [col u t (ImmData.parent z)]
  pending : p.U = [] ∧ p.W = []
  members : p.dual.S = ImmDual.sets ParityPriceMotion.S (T u) (ImmData.gate z) (ImmData.child z)
  cuts : p.dual.cs = (ImmData.gate z)/2 :: ParityPriceMotion.cuts u t
  updated : p.M = y.M
  vert : p.dual.h = y.h
  cut : p.dual.q = y.q
  coords : p.g = RawStep.frame u t z y
  grid : axis p = RawStep.indices u t z
  prev : p.units.prev = z.forest.parent
  heights : p.units.depth = z.forest.depth
  inlet : ∀ n, p.atlas.I n = [ImmAtlas.input z.forest (ImmData.gate z) (D u) (n/2)]
  outlet : p.atlas.J = ImmAtlas.output (T u) (ImmData.gate z) (ImmData.child z)
  slots : (NextScan.queue p.g (axis p)).length ≤ (axis p).length
  distinct : (NextScan.queue p.g (axis p)).Nodup
  nz : y.M i j ≠ 0
  first : i ∈ ends (lines u)
  second : j ∈ ends (lines u)
  apart : i/2 ≠ j/2
  visible : i ≠ ImmData.gate z ∧ j ≠ ImmData.gate z
  outside : Outside p.g i j
  toward : Converging p.g i j
  edge : p.graph.edge i j
  exactWeak : ¬ Strong p.g i j → discover p = some (i,j) ∨ discover p = some (j,i)
  branch : (Strong p.g i j ∧ (meet p = some (i,j) ∨ meet p = some (j,i))) ∨
    (meet p = none ∧ (discover p).isSome = true ∧ ¬ Strong p.g i j)

def Selected (t : ParityInit.Table Nat F) (z : Result P)
    (y : ImmRun.Move F P) (i j : Nat) :=
  ∃ p, Hit u (t:=t) (z:=z) y p i j

theorem choose (hy : ImmRun.Checked u sc h m y) :
    ∃ i j, RawStep.inspect u t z y = some (i,j) ∧ Selected u t z y i j := by
  obtain ⟨_,_,_,_,_,_,f,eqM,eqH,eqQ⟩ := hy
  let b := ready u sc h.1 h.2.2.2 m
  let p := Renew.panel u sc b h.1 h.2.2.2 h.2.2.1 f
  have ok := Renew.valid u sc b h.1 h.2.2.2 h.2.2.1 f
  have E : p.g = RawStep.frame u t z y := by
    unfold RawStep.frame
    rw [eqH,eqQ]
    rfl
  have C : p.M = y.M := eqM.symm
  have A : axis p = RawStep.indices u t z := rfl
  obtain ⟨i,j,run,nz,o,c,e,choice⟩ := HitStep.matches ok
    (Renew.sides u sc b h.1 h.2.2.2 h.2.2.1 f) (Renew.opens u sc b h.1 h.2.2.2 h.2.2.1 f)
  obtain ⟨li,lj,ne,ig,jg⟩ := LiveEnds.details u sc b h.1 h.2.2.2 h.2.2.1 f i j nz o c
  refine ⟨i,j,?_,p,ok,rfl,rfl,rfl,rfl,⟨rfl,rfl⟩,rfl,rfl,C,eqH.symm,eqQ.symm,E,A,rfl,rfl,fun _ => rfl,rfl,
    NextScan.slots _ _,NextScan.distinct _ _ ok.nd,?_,li,lj,ne,⟨ig,jg⟩,o,c,e,ExactHit.agree ok (Renew.sides u sc b h.1 h.2.2.2 h.2.2.1 f) run,choice⟩
  · rw [RawStep.inspect,←E,←C,←A]
    exact run
  · rw [←C]
    exact nz

theorem from_input (e : ParityEncounter.run u sc = .merge t z) (now : immediate z = true) :
    ∃ (pre : Pending u sc t z) (y : ImmRun.Move F P) (i j : Nat),
      RawStep.chain u sc = some (y,(i,j)) ∧ ImmRun.Checked u sc pre now y ∧
      Selected u t z y i j := by
  obtain ⟨pre,y,h₁,h₂⟩ := ImmRun.from_input u sc e now
  obtain ⟨i,j,k,s⟩ := choose u sc pre now y h₂
  refine ⟨pre,y,i,j,?_,h₂,s⟩
  simp only [ImmRun.run,e,now,↓reduceIte] at h₁
  simp [RawStep.chain,e,now,h₁,k]

#print axioms choose
#print axioms from_input
end PickStep
