import PortChartSweepCue

/-! The fixed descriptor list simulates all logical probes, including zero touches. Each command is legal; entire sweep preserves width and ownership. This statement does not require any machine-supplied success flag. -/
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

variable [DecidableEq F]

inductive Plays (N : Nat) : Store F → List Cue → Store F → Prop
  | stop (st : Store F) : Plays N st [] st
  | fire {u v z : Store F} {c : Cue} {cs : List Cue} (legal : c.Legal N)
      (step : FiveStore.step u (c.code F)=some v) (tail : Plays N v cs z) :
      Plays N u (c::cs) z

def Within (N : Nat) (s : Frontline F P) := ∀ i∈s.desk.shelf.axes,i<N
def Realized (s : Frontline F P) (store : Store F) :=
  Match s.desk store ∧ Owned store (owns s.desk s.mark)

variable [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P} {u : Input F P} {w : Books P} {xs : List Nat}

namespace Visit
variable (v : Visit sc u w s i z)
include v
theorem beforeStation : Station sc u s w := by
  cases v with
  | skip h _ _ => exact h
  | edit h _ _ => exact h

theorem missed (e : stage s i=none) : z=s := by
  cases v with
  | skip => rfl
  | edit h p key =>
    rw [issued p h.armed.ready.live h.armed.ready.side key] at e
    contradiction

theorem issue (e : stage s i=some r) (space : Within N s) :
    (card s i r).Legal N := by
  obtain ⟨⟨plus,prev,key⟩,_⟩ := stageEq.mp e
  have state := v.beforeStation
  have a := state.armed.ready.live
  exact ⟨space _ (state.escrow.marks _ _ key).1,
    space _ (a.live (a.book.parent _ _ plus prev).1),space _ (a.live plus)⟩

theorem execute (e : stage s i=some r) (repr : Realized s store) :
    ∃ post,FiveStore.step store ((card s i r).code F)=some post ∧
      Realized z post ∧ width post=width store := by
  obtain ⟨post,step,own,len,match'⟩ := fire v.beforeStation e repr.1 repr.2
  refine ⟨_,step,?_,len⟩
  cases v with
  | skip _ _ q =>
    have zero := inactive q (stageEq.mp e).1
    exact ⟨fun j row k col=>by rw [←zero];exact match' _ row _ col,own⟩
  | @edit l h p key =>
    have eq := Option.some.inj (e.symm.trans (issued p h.armed.ready.live h.armed.ready.side key))
    subst l
    exact ⟨match',own⟩
end Visit

theorem Pass.plays (path : Pass sc u w s xs z)
    (repr : Realized s store) (space : Within N s) :
    ∃ post, Plays N store (deck s xs) post ∧ Realized z post ∧ width post=width store := by
  induction path generalizing store with
  | stop => exact ⟨_,.stop _,repr,rfl⟩
  | @more start mid last i xs v tail ih =>
    have eq := v.structural
    have bound : Within N mid := by unfold Within;rw [eq.2.2.2.1];exact space
    rw [deck]
    cases e : stage start i with
    | none =>
      have same := v.missed e
      subst mid
      exact ih repr space
    | some r =>
      obtain ⟨tmp,go,state,len⟩ := v.execute e repr
      obtain ⟨post,run,fin,size⟩ := ih state bound
      rw [deckEq eq.1 eq.2.1] at run
      exact ⟨_,.fire (v.issue e space) go run,fin,size.trans len⟩

#print axioms Visit.execute
#print axioms Pass.plays
end PortChart.Exit.Sweeper
