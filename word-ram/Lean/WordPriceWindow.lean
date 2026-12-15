import WordPriceOrigin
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


structure Window (π : Axis (Lex P)) (M B : Nat) (s : Frontline F P) (w : Books P) : Prop where
  raw : ∀i∈s.desk.shelf.axes, π.Small M (w.p i)
  face : ∀k∈w.cs, π.Small B (w.q k)
  history : Stored π M s.desk

theorem Window.mono (a : Window π M B s w) (em : M≤H) (eb : B≤A) : Window π H A s w :=
  ⟨fun _ m => (a.raw _ m).mono em,fun _ m => (a.face _ m).mono eb,
   fun _ m => (a.history _ m).mono em⟩

theorem Window.price (a : Window π M B s w) (m : i∈s.desk.shelf.axes)
    (len : w.cs.length≤n) :
    π.Small (M+n*B) (height w.sets w.cs w.p w.q i) :=
  (a.raw i m).sub (depthFee len a.face)

theorem Window.structural (a : Window π M B s w)
    (book : z.desk.s=s.desk.s) (axes : z.desk.shelf.axes=s.desk.shelf.axes) :
    Window π M B z w := by
  exact ⟨by rw [axes];exact a.raw,a.face,by unfold Stored; rw [axes,book];exact a.history⟩

end WordSize
