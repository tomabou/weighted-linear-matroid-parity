import PortChartSweepPlays

/-! Four index words per shear: donor, parent, target, then a branch tag. Tags 0/2 straddle register 19's unit, and the taken arm restores equality. No runtime field-branch or instruction chosen by a proof. -/
namespace PortChart.Exit.Sweeper
open Lean.Grind ParityCode ParityPrice
open FiveStore (Store eval dense width)
open FiveStoreBudget (tick)
open StencilRelink (Buffer Frame)
open StencilShearLoop (Args fee cmd)
open RollCode (Tape)
open TensorBlocks (Table)
open PortOwnership (Owned)
open ForestLine.Executable (Desk Frontline Shelf)
open ForestLine (Touch)
open ParityProjection (perform turn)
variable {F P : Type} [Field F] {i j r d : Nat} {s z : Frontline F P}
  {a : Desk F P} {store post : Store F} {t : Table} {N b D : Nat} {x : Tape F}
set_option maxHeartbeats 600000
set_option maxRecDepth 4000

namespace Driver
open StencilCode ParityMachine
open StencilShearScalar (Labels)
open RollCode (setI)
open StencilPort (header)
variable {v y : Tape F} {e : Cue} {cs : List Cue} {m j' : Nat}

def tag (e : Cue) := if e.column then 2 else 0

def words (x : Tape F) : Nat → List Cue → Prop
  | _,[] => True
  | p,e::es =>
    x.ix p=e.donor ∧ x.ix (p+1)=e.stem ∧ x.ix (p+2)=e.target ∧
      x.ix (p+3)=tag e ∧ words x (p+4) es

structure Input (D : Nat) (x : Tape F) (cs : List Cue) : Prop where
  low : D≤x.ix 25
  stop : x.ix 26=x.ix 25+4*cs.length
  data : words x (x.ix 25) cs

structure Advanced (D : Nat) (x y : Tape F) : Prop where
  ptr : y.ix 25=x.ix 25+4
  fixed : ∀ i,i=26 ∨ D≤i → y.ix i=x.ix i

omit [Field F] in
theorem words.keep (g : ∀ i,D≤i → y.ix i=x.ix i) (lo : D≤m)
    (w : words x m cs) : words y m cs := by
  induction cs generalizing m with
  | nil => trivial
  | cons e es ih =>
    rw [words] at w ⊢
    rw [g _ lo,g _ (by omega),g _ (by omega),g _ (by omega)]
    exact ⟨w.1,w.2.1,w.2.2.1,w.2.2.2.1,ih (by omega) w.2.2.2.2⟩

omit [Field F] in
theorem Input.tail (a : Input D x (e::cs)) (g : Advanced D x y) : Input D y cs := by
  have l := a.low
  refine ⟨by rw [g.ptr];omega,?_,?_⟩
  · rw [g.ptr,g.fixed _ (.inl rfl),a.stop,List.length_cons]
    omega
  rw [g.ptr]
  exact words.keep (fun _ h=>g.fixed _ (.inr h)) (by omega) a.data.2.2.2.2

def fetch : StencilCode.Cmd :=
  .atom (.get 22 25) ;;ₜ .atom (.inc 25) ;;ₜ
  .atom (.get 23 25) ;;ₜ .atom (.inc 25) ;;ₜ
  .atom (.get 24 25) ;;ₜ .atom (.inc 25) ;;ₜ
  .atom (.get 18 25) ;;ₜ .atom (.inc 25) ;;ₜ .atom (.set 19 1)

def got (x : Tape F) :=
  let a := StencilCode.act (StencilCode.act x (.get 22 25)) (.inc 25)
  let b := StencilCode.act (StencilCode.act a (.get 23 25)) (.inc 25)
  let c := StencilCode.act (StencilCode.act b (.get 24 25)) (.inc 25)
  let d := StencilCode.act (StencilCode.act c (.get 18 25)) (.inc 25)
  StencilCode.act d (.set 19 1)

theorem fetched [DecidableEq F] (x : Tape F) : StencilCode.Runs fetch x (got x) 9 := by
  unfold fetch got
  exact .seq (.atom _ _) (.seq (.atom _ _) (.seq (.atom _ _) (.seq (.atom _ _)
    (.seq (.atom _ _) (.seq (.atom _ _) (.seq (.atom _ _) (.seq (.atom _ _) (.atom _ _))))))))

theorem hold (x : Tape F) : StencilQuiet.Hold x (got x) := by
  refine ⟨?_,fun _ _ _=>rfl⟩
  intro i g
  unfold StencilQuiet.Fixed at g
  simp [got,StencilCode.act,RollCode.setI,ParityMachine.put,show i≠22 by omega,show i≠23 by omega,show i≠24 by omega,
    show i≠18 by omega,show i≠19 by omega,show i≠25 by omega]

theorem cursor (b₀ : Buffer t store N b D x) : Advanced D x (got x) := by
  have := StencilShearOne.big b₀
  refine ⟨?_,fun i cond=>?_⟩
  · simp [got,StencilCode.act,RollCode.setI,ParityMachine.put]
  simp [got,StencilCode.act,RollCode.setI,ParityMachine.put,show i≠22 by omega,show i≠23 by omega,show i≠24 by omega,
    show i≠18 by omega,show i≠19 by omega,show i≠25 by omega]

theorem decode (low : 27≤D) (h : Input D x (e::cs)) :
    StencilShearScalar.Labels (got x) e.donor e.stem e.target ∧ (got x).ix 18=tag e ∧ (got x).ix 19=1 := by
  have w := h.data
  rw [words] at w
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  all_goals simp [got,StencilCode.act,RollCode.setI,ParityMachine.put] <;> have big := h.low <;> grind only

#print axioms fetched
#print axioms cursor
#print axioms decode
end Driver
end PortChart.Exit.Sweeper
