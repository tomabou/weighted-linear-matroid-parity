import WordPriceKeys
import WordSenderReach

/-! A common-origin rescaling of the *actual* lazy deadline scan.
Its key is elapsed time minus the present origin, even for mixed heads.
No price is halved by a test; the half in score is a semantic specification. -/
namespace WordClockMin
open WordSize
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
  {go : Rotor.Ready sc u x} {bs : List Bill} {T : TensorBlocks.Table} {f : Nat × Nat} {v0 : Lex P}
  {routes : Nat → List Nat} {storage : Nat → Nat → List Nat}

open ParityDefect (single)
variable {L : List Nat} {h : Harvest F P} {g : Nat × Nat}
open ParityPriceDigits (count)


def score (sc : Scalars P) (o a b : Lex P) (pp : Bool) :=
  if pp then half sc (a-o + (b-o)) else a-o+b

abbrev o (x : Sheet F P) := x.line.desk.s.origin
abbrev role (x : Sheet F P) := x.line.desk.s.g.role
abbrev hgt (x : Sheet F P) := x.line.desk.s.g.h
abbrev task (x : Sheet F P) := x.line.desk.task x.cap

def both (x : Sheet F P) (g : Nat × Nat) :=
  decide (role x g.1=.plus ∧ role x g.2=.plus)

def pair (sc : Scalars P) (x : Sheet F P) (g : Nat × Nat) :=
  score sc (o x) (hgt x g.1) (hgt x g.2) (both x g)

def bid (x : Sheet F P) (k : Nat) := x.book.q k - o x
def falling (x : Sheet F P) := x.book.falling x.line.desk x.line.mark
def first (x : Sheet F P) := ParityEnumerate.best (falling x) (bid x) x.book.cs

theorem stable (x : Sheet F P) :
    first x=x.book.winner x.line.desk x.line.mark := by
  unfold first Books.winner falling
  generalize x.book.cs=cs
  induction cs with
  | nil => rfl
  | cons j js ih =>
    rw [ParityEnumerate.best,ParityEnumerate.best,ih]
    split
    · split
      · rfl
      · unfold bid;split <;> split <;> grind
    · rfl

theorem scaled (sc : Scalars P) (x : Sheet F P) (g : Nat × Nat) :
    FiveScan.due (task x) g = (o x+pair sc x g)+(o x+pair sc x g) := by
  change (if role x g.1=.plus ∧ role x g.2=.plus then hgt x g.1+hgt x g.2
    else (hgt x g.1+hgt x g.2)+(hgt x g.1+hgt x g.2)) = _
  unfold pair score both
  simp only [decide_eq_true_eq]
  split
  · have := halves sc (hgt x g.1-o x+(hgt x g.2-o x));grind only
  · grind only

theorem compare (sc : Scalars P) (x : Sheet F P) (g f : Nat × Nat) :
    FiveScan.earlier (task x) g f = decide (pair sc x g ≤ pair sc x f) := by
  rw [FiveScan.earlier,scaled sc,scaled sc]
  apply decide_eq_decide.mpr
  grind only

def cutoff (x : Sheet F P) (v : Lex P) : Bool :=
  match first x with
  | none => true
  | some k => decide (¬ bid x k ≤ v)

theorem before (sc : Scalars P) (x : Sheet F P) (g : Nat × Nat) :
    FiveScan.below (task x) (FiveScan.due (task x) g) = cutoff x (pair sc x g) := by
  rw [FiveScan.below,scaled sc,cutoff,stable]
  rw [show (task x).cap=x.cap from rfl]
  unfold Sheet.cap Books.cap
  cases x.book.winner x.line.desk x.line.mark with
  | none => rfl
  | some k =>
    simp only [Option.map_some,bid]
    apply decide_eq_decide.mpr
    grind only

theorem lower (sc : Scalars P) (x : Sheet F P) (g : Nat × Nat) :
    FiveScanFast.lower (task x) g.1 g.2 = decide (¬ o x+pair sc x g≤0) := by
  change decide (¬ hgt x g.1+hgt x g.2≤0)=_
  apply decide_eq_decide.mpr
  unfold pair score
  split
  · have := halves sc (hgt x g.1-o x+(hgt x g.2-o x));grind only
  · grind only

theorem upper (sc : Scalars P) (x : Sheet F P) (g : Nat × Nat) :
    FiveScanFast.upper (task x) g.1 (both x g) g.2 = cutoff x (pair sc x g) := by
  rw [←before,FiveScanFast.upper,FiveScan.due,deadline]
  simp only [both,decide_eq_true_eq]
  rfl

theorem eligible (sc : Scalars P) (x : Sheet F P) (g : Nat × Nat) :
    FiveScan.eligible (task x) g =
      (decide (role x g.1=.plus ∧ (role x g.2=.plus ∨ role x g.2=.idle) ∧
        (task x).g.block g.1 ≠ (task x).g.block g.2 ∧
        (task x).g.pos g.1 ≠ (task x).g.pos g.2) &&
      decide (¬ o x+pair sc x g≤0) && cutoff x (pair sc x g)) := by
  rw [FiveScan.eligible,before sc,←lower sc]
  apply Bool.eq_iff_iff.mpr
  simp only [FiveScanFast.lower,Bool.and_eq_true,decide_eq_true_eq,and_assoc]
  rfl

#print axioms stable
#print axioms compare
#print axioms eligible
end WordClockMin

