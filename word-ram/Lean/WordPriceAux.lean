import WordPriceInterior
namespace WordSize
open Lean.Grind ParityCode ParityPrice ParityGuard ParityProgressWitness ParityShieldPort
  PortChart.Exit ForestLine.Executable
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
set_option linter.unusedSectionVars false
variable {F P : Type} [IntModule P] [LE P] [DecidableLE P] [DecidableEq F] [Field F]
  {sc : Scalars P} {u : Input F P} {a : Desk F P} {s : Frontline F P}
  {w : Books P} {mark : Nat → Option Nat}
  {i j k d t B S M A H n : Nat} {δ : Lex P} {π : Axis (Lex P)}

variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {z : Frontline F P} {v : Books P} {c : Cutout}

open ParityBud BoardWalk RoundState RoundState.Rotor Reopen
open PortController (span grand)
variable {x y e : Sheet F P} {D E : PortLedger.Record} {bill : Bill}
  {go : Rotor.Ready sc u x} {bs : List Bill} {T : Nat}

open ParityDefect (single)
variable {L : List Nat} {h : Harvest F P} {g : Nat × Nat}
open ParityPriceDigits (count)


def Axis.twiceRead {X : Type} [IntModule X] (a : Axis X) : Axis X where
  R x z := a.R (x+x) z
  zero := by rw [show (0:X)+0=0 by grind];exact a.zero
  add := by
    intro x y i j r s
    rw [show x+y+(x+y)=x+x+(y+y) by grind only]
    exact a.add r s
  neg := by
    intro x i r
    rw [show -x + -x = -(x+x) by grind only]
    exact a.neg r
  half := fun p => a.half p
  unique := fun p q => a.unique p q

def aux (sc : Scalars P) := (Axis.scalar sc).auxiliary.twiceRead

def scale (u : Input F P) := 32^grand u

open ParityPriceRead (Enc)
theorem codeBound {f : Nat→Int} (ls : List Nat) (small : ∀ l, -4≤f l ∧ f l≤4) :
    (ParityRoute.code f ls).natAbs < 32^ls.length := by
  induction ls with
  | nil => exact Nat.zero_lt_one
  | cons i t ih =>
    have := small i
    rw [List.length_cons,Nat.pow_succ,ParityRoute.code]
    omega

theorem storedTag {f : Nat→Int} (v : WordRelative.Tagged sc (List.range (grand u)) δ f)
    (small : ∀ l, -4≤f l ∧ f l≤4) : (aux sc).Small (scale u) δ := by
  have h := codeBound (List.range (grand u)) small
  rw [List.length_range] at h
  exact ⟨_,v,Nat.le_of_lt h⟩

theorem taggedWhole {r : Int} (v : Enc sc δ r) (b : r.natAbs≤S) : (aux sc).Whole S δ :=
  ⟨r,ParityPriceRead.add sc v v,b⟩

theorem auxBasis (ready : Rotor.Ready sc u x) (track : Tracked u x D) :
    Basis (aux sc) (scale u) (2*grand u) x.line x.book := by
  have st := ready.state.mounted.st
  refine ⟨?_,?_,tickets ready track⟩
  · intro i pos
    have cat := st.armed.ready.live.book
    let r : x.line.desk.s.Sender := ⟨i,pos⟩
    have val : Enc sc (x.line.desk.s.g.h i - x.line.desk.s.origin)
        (ParityRoute.code (cat.tree.digit r) x.line.desk.s.ls) := cat.tree.encode cat.equation r
    rw [ready.state.folios.correspon.labels] at val
    apply taggedWhole val
    have h := codeBound (f:=cat.tree.digit r) (List.range (grand u))
      (fun j => by have := cat.tree.bounded r j;omega)
    rw [List.length_range] at h
    exact Nat.le_of_lt h
  intro i m d mark ne
  obtain ⟨l,ml,_,scope⟩ := st.ports.top _ _ mark
  obtain ⟨_,a,b⟩ := WordRelative.Signed.interiorTag ready.state.toRoundInvariant m
    ⟨l,ml,(scope i m).mpr ⟨rfl,ne⟩⟩
  exact storedTag a b

#print axioms auxBasis
end WordSize

