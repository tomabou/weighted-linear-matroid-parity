import WordLowSchedule
namespace WordRAM.Native.Low32.Flat
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open Reopen Reopen.Gauge
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {h : Harvest F P} {w : Books P} {r t i : Nat} {A : Nat→Lex P}

/-- Physical edges in the shared Low32 tape, interpreted over the full price group.
Only one nontrivial addition per retained cut (using its available q). -/
def Links (w : Books P) (r : Nat) (a : Nat→Lex P) : Prop :=
  a 0=0 ∧ ∀j<w.cs.length, a (r+2*j+1) =
    a (top r w (tip w (key w j)) j)+w.q (key w j)

theorem Links.accum (d : Docket w) (m : Links w r A) (le : t≤w.cs.length) :
    A (top r w i t)=paid w t i := by
  induction t generalizing i with
  | zero=>exact m.1
  | succ t ih=>
    rw [pay le,top]
    split
    next on=>rw [m.2 _ le,prior d le on];exact congrArg (·+_) (ih (by omega))
    exact ih (by omega)

theorem Links.full (d : Docket w) (m : Links w r A) (i : Nat) :
    A (top r w i w.cs.length)=Spine.depths w i := by
  rw [m.accum d (Nat.le_refl _),paid,List.take_length]
  rfl

def grow (w : Books P) (r : Nat) : Nat→Nat→Lex P
  | 0=>fun _=>0
  | t+1=>let a:=grow w r t
         let val:=a (top r w (tip w (key w t)) t)+w.q (key w t)
         fun j=>if j=r+2*t+1 then val else a j

theorem grown (pos : 0<r) (w : Books P) (t : Nat) :
    (grow w r t) 0=0 ∧ ∀j<t, grow w r t (r+2*j+1)=
      grow w r t (top r w (tip w (key w j)) j)+w.q (key w j) := by
  induction t with
  | zero=>exact ⟨rfl,by simp⟩
  | succ t ih=>
    constructor
    · rw [grow];simp [ih.1]
    intro j lt
    have lim:=bounded (w:=w) pos (tip w (key w j)) j
    simp only [grow,ite_eq_right (show top r w (tip w (key w j)) j≠r+2*t+1 by omega)]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with m|rfl
    · rw [ite_eq_right (by omega)];exact ih.2 _ m
    simp

theorem physicalDepth (a : h.Contact sc u) (pos : 0<r) :
    let w:=reserve h.board
    let table:=grow w r w.cs.length
    Links w r table ∧ ∀i,table (top r w i w.cs.length)=Spine.depths w i := by
  have L:Links (reserve h.board) r (grow (reserve h.board) r (reserve h.board).cs.length):=grown pos _ _
  exact ⟨L,L.full (Docket.vault a.vault)⟩

#print axioms physicalDepth
end WordRAM.Native.Low32.Flat
