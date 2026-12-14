import PortChartRoundRelease
import PortChartRoundEdit
import BoardSample

/-! Every positive call consumes the actual earliest event in the physical
axis order. If a falling mask matures at the same instant, the priority
is release, never a speculative contact-only advance. -/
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
variable {R C : List Nat}


namespace RoundState
variable (a : RoundState sc u s w routes storage)
include a
local notation "Cap" => w.cap s.desk s.mark
local notation "Notes" => signedNotes s.desk s.mark (indexWords s w storage)

theorem capPositive : ∀x, (Cap)=some x → 0<x := by
  intro x e
  obtain ⟨k,_,mk,fall,rfl⟩:=Books.capRead e
  have paid : 0<w.q k:=(a.live k mk).resolve_right (fun m=>m.notFalling fall)
  grind

structure Trigger (a : RoundState sc u s w routes storage) (δ : Lex P) : Prop where
  closed : Closed s.desk.s.g s.desk.shelf.M
  timed : s.desk.timed (Cap) sc=some δ
  pos : 0<δ
  first : First s.desk.s.g (fun x=>(Cap)=some x) s.desk.shelf.M (δ+δ)
  ordered : ∀{R C:List Nat}, R.Perm s.desk.shelf.rows → C.Perm s.desk.shelf.cols →
    s.desk.orderedTime (Cap) R C sc=some δ ∧
      (FiveScan.run (s.desk.ordered (Cap) R C)).time=some (δ+δ)
  opened : (Cap)=some (δ+δ) ∨ ¬Closed (s.shift δ).desk.s.g (s.shift δ).desk.shelf.M

theorem trigger (closed : Closed s.desk.s.g s.desk.shelf.M)
    (timed : s.desk.timed (Cap) sc=some δ) : Trigger a δ := by
  have live:=a.mounted.st.armed.ready.live
  obtain ⟨_,pos,_,opened⟩:=live.runFast closed a.capPositive timed
  refine ⟨closed,timed,pos,(Desk.exactly live.sparse).mp timed,?_,opened⟩
  intro R C rows cols
  rw [Desk.order_eq live.sparse rows cols,Desk.reorder live.sparse rows cols]
  exact ⟨timed,Desk.receipt live.sparse timed⟩

theorem choose (deficit : 0<defect s.desk.shelf.B (graph u))
    (closed : Closed s.desk.s.g s.desk.shelf.M) : ∃δ,Trigger a δ := by
  obtain ⟨δ,time⟩:=a.mounted.st.hasTime a.mounted.free a.even deficit closed
  exact ⟨δ,a.trigger closed time⟩

theorem chooseOrdered (closed : Closed s.desk.s.g s.desk.shelf.M)
    (rows : R.Perm s.desk.shelf.rows) (cols : C.Perm s.desk.shelf.cols)
    (ordered : s.desk.orderedTime (Cap) R C sc=some δ) : Trigger a δ := by
  rw [Desk.order_eq a.mounted.st.armed.ready.live.sparse rows cols] at ordered
  exact a.trigger closed ordered

structure Advance (a : RoundState sc u s w routes storage) (δ : Lex P) : Prop where
  event : Trigger a δ
  notMature : (Cap)≠some (δ+δ)
  state : RoundState sc u (s.shift δ) (w.tick s.desk s.mark δ) routes storage
  basis : (s.shift δ).desk.shelf.B=s.desk.shelf.B
  paid : (w.tick s.desk s.mark δ).paidAll
  credit : (s.shift δ).desk.stock ≤ s.desk.stock+1
  openNow : ¬Closed (s.shift δ).desk.s.g (s.shift δ).desk.shelf.M
  liveNext : (s.shift δ).next.isSome=true ∨
      ∃i j,(s.shift δ).desk.meet=some (i,j) ∧
        (s.shift δ).desk.ancestorAt i≠(s.shift δ).desk.ancestorAt j

theorem advance (event : Trigger a δ) (off : (Cap)≠some (δ+δ)) : Advance a δ := by
  have g:=a.shift event.closed event.timed event.pos off
  have openNow := event.opened.resolve_left off
  refine ⟨event,off,g,rfl,(a.live.listed.all a.mounted.st event.timed event.pos).mpr off,
    Desk.afterClock _ _,openNow,?_⟩
  cases e:(s.shift δ).next with
  | some _ => exact .inl rfl
  | none =>
    rcases g.mounted.st.armed.ready.halt e with still|⟨i,j,hit,neq,_⟩
    · exact False.elim (openNow still.2.2)
    exact .inr ⟨i,j,hit,neq⟩

theorem orderedStep (same : l.desk=s.desk)
    (deficit : 0<defect s.desk.shelf.B (graph u))
    (no : s.desk.meet=none) (empty : s.desk.discover=none)
    (rows : R.Perm s.desk.shelf.rows) (cols : C.Perm s.desk.shelf.cols)
    (spare : l.FreePair t d) :
    ∃δ,s.desk.orderedTime (Cap) R C sc=some δ ∧ Trigger a δ ∧
      (Advance a δ ∨ ((Cap)=some (δ+δ) ∧ ∃k q,Release a l δ t d k q)) := by
  have shut:=a.mounted.st.armed.ready.live.closed no empty
  obtain ⟨δ,f⟩:=a.choose deficit shut
  refine ⟨δ,(f.ordered rows cols).1,f,?_⟩
  by_cases cap : (Cap)=some (δ+δ)
  · exact .inr ⟨cap,a.releaseFresh same shut f.timed f.pos cap spare⟩
  exact .inl (a.advance f cap)

#print axioms capPositive
#print axioms trigger
#print axioms choose
#print axioms chooseOrdered
#print axioms advance
#print axioms orderedStep
end RoundState

end PortChart.Exit
