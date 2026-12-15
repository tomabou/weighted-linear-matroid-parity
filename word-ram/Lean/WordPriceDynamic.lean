import WordPriceRun
import WordPriceCash
import WordPriceRenew
import WordMainSenders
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


theorem Window.general (p : Window π M B s w) (sent : Senders π A s.desk) :
    Interior π (M+A) s.desk s.mark w ∧ Senders π (M+A) s.desk ∧ Stationary π M s.desk s.mark w :=
  ⟨fun i m _ _ _ => (p.raw i m).mono (by omega),
   fun i m => (sent i m).mono (by omega),fun i m _ => p.raw i m⟩

theorem Window.integral (p : Window π M B x.line x.book)
    (tr : Rotor.Debit go D y E bill) (o : π.Small A (now x))
    (wt : Weight π S sc u) (src : Tether π S u x.line) :
    ∃ N,π.Small N (now y) := by
  have h := go.state.mounted.st
  have send := WordRelative.Main.senders go.state.toRoundInvariant wt src
  cases tr.event with
  | edit step _ =>
    have eq := (WordRelative.edit h step).origin
    refine ⟨A,?_⟩
    simp only [now,Sheet.next];rw [eq,show x.line.desk.s.origin-0=x.line.desk.s.origin by grind only];exact o
  | @join i j t d _ _ _ fr _ =>
    have eq := (observed (w:=x.book) fr (x.line.desk.route x.line.mark (x.line.desk.indexedFork i j))).1
    refine ⟨A,?_⟩
    exact Eq.mpr (congrArg (π.Small A) eq) o
  | rise => exact ⟨A,o⟩
  | @pulse δ closed trail _ act =>
    obtain ⟨a,_,_,c,_⟩ := trail.structural
    have pre := (go.before closed).state.mounted.st
    obtain ⟨m₁,m₂,m₃⟩ := (p.structural (z:=x.pre.line) a c).general
      (A:=((x.line.desk.shelf.axes.length+1)*((grand u+1)*S)))
      (by unfold Senders;rw [a];exact send)
    exact ⟨_,timed pre m₁ m₂ m₃ act.event.timed⟩
  | @release δ _ _ _ _ _ _ closed trail _ same _ evt cap old _ =>
    obtain ⟨a,_,_,c,_⟩ := trail.structural
    have pre := (go.before closed).state.mounted.st
    obtain ⟨m₁,m₂,_⟩ := (p.structural (z:=x.pre.line) a c).general
      (A:=((x.line.desk.shelf.axes.length+1)*((grand u+1)*S)))
      (by unfold Senders;rw [a];exact send)
    have q := (Reissue.release old evt same).time
    change _ = x.pre.line.desk.s.origin-δ at q
    have i := capped pre m₁ m₂ cap
    exact ⟨_,Eq.mpr (congrArg (π.Small _) q) i⟩



theorem Window.debit (p : Window π M B x.line x.book)
    (tr : Rotor.Debit go D y E bill) (len : x.book.cs.length≤n)
    (f : π.Small A (now x-now y)) :
    Window π (M+A+n*(B+2*A)+n*(B+2*A)) (B+2*A) y.line y.book := by
  have st := go.state.mounted.st
  have le := Nat.mul_le_mul_left n (show B≤B+2*A by omega)
  revert f
  cases tr.event with
  | edit step _ => exact fun _ => (p.edit len st step).mono (by omega) (by omega)
  | join hit same fr _ => exact fun _ => (p.fuse len st hit same fr).mono (by omega) (by omega)
  | rise =>
    intro _
    refine Window.mono (M:=M) (B:=B) ?_ (by omega) (by omega)
    exact ⟨p.raw,p.face,p.history⟩
  | @pulse δ _ trail _ _ =>
    intro f
    obtain ⟨a,_,_,c,_⟩ := trail.structural
    change π.Small A (x.line.desk.s.origin-(x.pre.line.desk.s.origin-δ)) at f
    rw [a,show x.line.desk.s.origin-(x.line.desk.s.origin-δ)=δ by grind only] at f
    exact ((p.structural (z:=x.pre.line) a c).tick f).mono (by omega) (by omega)
  | @release δ _ _ _ _ _ _ _ trail _ same _ evt _ old _ =>
    intro f
    obtain ⟨a,_,_,c,_⟩ := trail.structural
    have q := (Reissue.release old evt same).time
    change _ = x.pre.line.desk.s.origin-δ at q
    rw [a] at q
    have fq := congrArg (fun r => π.Small A (x.line.desk.s.origin-r)) q
    have val := Eq.mp fq f
    change π.Small A (x.line.desk.s.origin-(x.line.desk.s.origin-δ)) at val
    rw [show x.line.desk.s.origin-(x.line.desk.s.origin-δ)=δ by grind only] at val
    exact (p.structural (z:=x.pre.line) a c).cash old evt same len val

#print axioms Window.integral
#print axioms Window.debit
end WordSize
