import PortChartRoundMeter
/-!
Reference signed search dispatcher. Every datum of the successor is a
function of the old sheet; the proof fields never choose an event.
Labels and the analytic rank are deliberately absent from the sheet.
The signed physical implementation still has to simulate this code.
-/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable
open ParityDefect (defect)
open ParityBridge (Basis)
open PortPivot (normalized)
open Reopen Reopen.Gauge Reopen.Gauge.Heritage Reopen.Gauge.Mixed
open PortController (span)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
set_option maxRecDepth 7000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w : Books P}
  {xs routes : Nat→List Nat} {h : Harvest F P} {i j : Nat} {storage : Nat→Nat→List Nat}
variable {z : Frontline F P} {b : Books P} {k t d : Nat} {δ : Lex P}
open ParityGuard (Closed)
open ParityGuard ParityBud ParitySenderTrack BoardCalendar
open Station (forgetKey)
variable {l : Log F P} {q : Pocket F P} {r : Nat} {c : Cutout}

open Sweeper (Pass Clear sweep order)
open Chronicle
open PortController (grand)
variable {L:List Nat} {D E:PortLedger.Record} {label tag:Nat→Nat}

namespace RoundState
namespace Rotor


structure Sheet (F P:Type) where
  line : Frontline F P
  book : Books P
  routes : Nat→List Nat
  pages : Nat→Nat→List Nat

variable {x y z₁:Sheet F P}

def Sheet.debt (u:Input F P) (x:Sheet F P) := defect x.line.desk.shelf.B (graph u)

def Sheet.words (x:Sheet F P) := indexWords x.line x.book x.pages

def Sheet.harvest (x:Sheet F P) : Harvest F P :=
  let e:=x.line.desk.meet.getD (0,0)
  Harvest.signed x.line x.book x.words e.1 e.2

def Sheet.reenter (sc:Scalars P) (u:Input F P) (x:Sheet F P) : Sheet F P :=
  let h:=x.harvest
  ⟨Compact.next u h x.routes,Compact.accounts (span u) (reserve h.board),
    Compact.routed (span u) h x.routes,Compact.kept (span u) (reserve h.board) (h.reload sc u x.pages)⟩

def Sheet.next (x:Sheet F P) (z:Frontline F P) : Sheet F P :=
  ⟨z,x.book.next x.line,Stack.update x.line x.book x.routes,updateVolume x.line x.book x.pages⟩

def Sheet.pre (x:Sheet F P) : Sheet F P := {x with line:=Sweeper.sweep x.line}

def Sheet.shift (x:Sheet F P) (δ:Lex P) : Sheet F P :=
  {x with line:=x.line.shift δ,book:=x.book.tick x.line.desk x.line.mark δ}

def Sheet.instead (_x:Sheet F P) (q:Pocket F P) (keep:Nat→Nat→List Nat) : Sheet F P :=
  ⟨q.result.front,q.result.book,q.pages,keep⟩

def Sheet.cap (x:Sheet F P) := x.book.cap x.line.desk x.line.mark

def Sheet.time (x:Sheet F P) (sc:Scalars P) := x.line.desk.timed x.cap sc

def Sheet.log (x:Sheet F P) := BoardCalendar.init x.line.desk

def Sheet.stamp (x:Sheet F P) := x.line.desk.vacant

structure Ready (sc:Scalars P) (u:Input F P) (x:Sheet F P) : Prop where
  state : RoundState sc u x.line x.book x.routes x.pages
  shield : Defended x.line x.book

def Tracked (u:Input F P) (x:Sheet F P) (D:PortLedger.Record) :=
  ∃label,Active u x.line x.book D label

structure Cursor (sc:Scalars P) (u:Input F P) where
  x : Sheet F P
  ok : Ready sc u x
  busy : 0<x.debt u
  metric : ∃D,Tracked u x D

variable (a:Ready sc u x)

def Ready.take (δ:Lex P) :=
  a.state.mounted.st.pull x.log
    (signedNotes x.line.desk x.line.mark x.words) x.routes δ x.stamp (x.stamp+1)

def Ready.refill (δ:Lex P) := a.state.mounted.st.refill x.log x.routes δ x.stamp x.pages

def Ready.apply (δ:Lex P) : Option (Sheet F P) :=
  if x.cap=some (δ+δ) then
    (a.take δ).map fun q=>x.instead q (a.refill δ)
  else some (x.shift δ)

include a in
theorem Ready.silence (idle:x.line.next=none) (off:x.line.desk.meet=none) :
    Closed x.line.desk.s.g x.line.desk.shelf.M := by
  rcases a.state.mounted.st.armed.ready.halt idle with h|⟨i,j,hit,_⟩
  · exact h.2.2
  rw [off] at hit
  contradiction

include a in
theorem Ready.before (closed:Closed x.line.desk.s.g x.line.desk.shelf.M) : Ready sc u x.pre := by
  have calm:=a.state.mounted.st.armed.ready.live.missed (a.state.closedTests closed).1
  have trail:=Sweeper.pass a.state.mounted.st calm (order x.line)
  exact ⟨a.state.swept a.shield trail,a.shield.sweep trail⟩

def Ready.step : Option (Sheet F P) :=
  match e:x.line.next with
  | some z => some (x.next z)
  | none =>
    match m:x.line.desk.meet with
    | some _ => none
    | none => (x.pre.time sc).bind ((a.before (a.silence e m)).apply)

include a
theorem Ready.stepEdit (e:x.line.next=some z) : a.step=some (x.next z) := by
  unfold Ready.step
  split
  next y h=>rw [Option.some.inj (h.symm.trans e)]
  next h=>rw [e] at h;contradiction

theorem Ready.stepDone (idle:x.line.next=none) (hit:x.line.desk.meet=some (i,j)) :
    a.step=none := by
  unfold Ready.step
  split
  next y h=>rw [idle] at h;contradiction
  split
  · rfl
  next off=>rw [hit] at off;contradiction

theorem Ready.stepClosed (idle:x.line.next=none)
    (closed:Closed x.line.desk.s.g x.line.desk.shelf.M) (e:x.pre.time sc=some δ) :
    a.step=(a.before closed).apply δ := by
  unfold Ready.step
  split
  next y h=>rw [idle] at h;contradiction
  split
  next m hit=>rw [(a.state.closedTests closed).1] at hit;contradiction
  rw [e];rfl

#print axioms Ready.stepEdit
#print axioms Ready.stepDone
#print axioms Ready.stepClosed
end Rotor
end RoundState
end PortChart.Exit
