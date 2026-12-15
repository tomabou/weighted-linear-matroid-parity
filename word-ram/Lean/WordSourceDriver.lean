import WordSourceLoop
import WordCoupon
import WordOrbit
import PortChartRoundEvent
namespace WordRelative
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ForestLine.Executable BoardCalendar PortPivot BoardWalk PortChart.Exit
open PortChart.Exit.RoundState PortChart.Exit.RoundState.Rotor
open ParityDefect (single)
open RebuildMove (bud tip)
open ForestLine.Executable.Desk (Response)

set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {s z : Frontline F P} {w : Books P}
  {l a : Log F P} {δ : Lex P} {xs : Legs}
  {r p t d i j k : Nat} {pool : Nat→Roster} {mark : Nat→Option Nat} {kids : List Nat}
  {routes : Nat→List Nat} {c : Cutout} {memo : Diary}
  {q : Tiles} {b : RebuildLive.State F (Lex P)} {m : k∈b.w.keys}
open Station (splitKey splitPool father dictionary remarks occupied forgetKey)
open BoardCalendar (orient itinerary)

open ParityPriceRead ParityRoute
open PortController (grand)
variable {storage : Nat→Nat→List Nat} {old : RoundState sc u s w routes storage}
  {ls : List Nat} {f g : Nat→Int} {X Y : Lex P}


open PortController SinglePortStart PortChart PortEvent ParityMachine ParityRectRun
open ParityPriceDigits (count)
open Chronicle WordOrbit
variable {x y : Sheet F P} {D E : PortLedger.Record} {go : Rotor.Ready sc u x} {bs : List Bill}
  {ts : List (WordAudit.Tick F P)} {ls0 : List (WordOrbit.Invoice F P)}

namespace Source
variable {c0 : Rotor.Cursor sc u} {n : Nat}

def after (c0 : Rotor.Cursor sc u) := (contactAt c0).x.reenter sc u

theorem drop (c0 : Rotor.Cursor sc u) : c0.x.debt u = (after c0).debt u + 2 :=
  (cycle c0).2.1.trans (cycle c0).2.2.1

def next (c0 : Rotor.Cursor sc u) (busy : 0 < (after c0).debt u) : Rotor.Cursor sc u :=
  ⟨after c0,(cycle c0).2.2.2.2.1,busy,(cycle c0).2.2.2.2.2⟩

/-- Execute n+1 searches followed by augmentation and deterministic restart.
An equality certifies the initial debt; no proof or journal is run-time data. -/
def solve : (n : Nat) → (c0 : Rotor.Cursor sc u) → c0.x.debt u = 2*(n+1) →
    Option (ParityLayout.Pairs Nat)
  | 0, c0, _ => (contactAt c0).x.harvest.result sc u
  | n+1, c0, h =>
    have d := drop c0
    solve n (next c0 (by omega)) (by change (after c0).debt u=2*(n+1);omega)

/-- One concrete contact and its witnessed full sequence of debit receipts. -/
structure Phase (c0 : Rotor.Cursor sc u) (ls0 : List (WordOrbit.Invoice F P)) : Prop where
  trace : ∃ D E bs ts, Rotor.Tracked u c0.x D ∧ WordOrbit.Chain c0.ok D (contactAt c0).x E bs ts ls0
  ready : Safe sc u c0.x
  endSafe : Safe sc u (contactAt c0).x
  post : Safe sc u (after c0)

theorem phase (h : Safe sc u c0.x) : ∃ ls0, Phase c0 ls0 := by
  obtain ⟨D,track⟩ := c0.metric
  obtain ⟨E,bs,ts,ls0,p⟩ := account c0 track
  have safe := h.phase p.accounts.1.driven
  exact ⟨ls0,⟨D,E,bs,ts,track,p⟩,h,safe.1,safe.2⟩

theorem Phase.bound (h : Phase c0 ls0) :
    ls0.length ≤ 32*grand u ∧ clocks ls0 ≤ 32*grand u ∧
    WordOrbit.covered ls0 ≤ 6*grand u ∧ exposed ls0 ≤ 3*grand u ∧
    WordOrbit.marked ls0 ≤ 3*grand u := by
  obtain ⟨D,E,bs,ts,t,p⟩ := h.trace
  exact p.bounds t c0.busy

/-- All prefix prices are on the lattice, including internals of each phase. -/
theorem Phase.prefix (h : Phase c0 ls0) {B : Nat} {q : Rotor.Cursor sc u} (p : Rotor.Tracked u c0.x D)
    (e : q = run B c0) : Safe sc u q.x := by
  subst q
  induction B generalizing c0 D ls0 with
  | zero => exact h.ready
  | succ n ih =>
    rcases WordAudit.nextOrStop c0.ok p c0.busy with ⟨stop,_⟩|⟨y,E,b,r,s,paid,_⟩
    · rw [halted _ _ stop]
      exact h.ready
    rw [front _ _ s]
    have safe : Safe sc u (more c0 s).x := h.ready.event paid.event
    obtain ⟨_,ph⟩ := phase (c0:=more c0 s) safe
    exact ih ph paid.next

inductive Journal : Rotor.Cursor sc u → List (List (WordOrbit.Invoice F P)) →
    Option (ParityLayout.Pairs Nat) → Prop where
  | endAt {c0 : Rotor.Cursor sc u} {ls0 : List (WordOrbit.Invoice F P)}
      (now : Phase c0 ls0) (stop : (after c0).debt u=0) :
      Journal c0 [ls0] ((contactAt c0).x.harvest.result sc u)
  | moreAt {c0 : Rotor.Cursor sc u} {ls0 : List (WordOrbit.Invoice F P)}
      {nexts : List (List (WordOrbit.Invoice F P))} {answer : Option (ParityLayout.Pairs Nat)}
      (now : Phase c0 ls0) (busy : 0 < (after c0).debt u)
      (rest : Journal (next c0 busy) nexts answer) : Journal c0 (ls0::nexts) answer

variable {nexts : List (List (WordOrbit.Invoice F P))} {answer : Option (ParityLayout.Pairs Nat)}

theorem solveJournal (pre : Safe sc u c0.x) (cnt : c0.x.debt u = 2*(n+1)) :
    ∃ nexts, Journal c0 nexts (solve n c0 cnt) := by
  induction n generalizing c0 with
  | zero =>
    obtain ⟨ls0,ph⟩ := phase pre
    rw [solve]
    exact ⟨_,.endAt ph (by have := drop c0;omega)⟩
  | succ n ih =>
    obtain ⟨ls0,ph⟩ := phase pre
    have d := drop c0
    have busy : 0 < (after c0).debt u := by omega
    have cnt' : (next c0 busy).x.debt u = 2*(n+1) := by change (after c0).debt u=_;omega
    obtain ⟨_,trail⟩ := ih ph.post cnt'
    rw [solve]
    exact ⟨_,.moreAt ph busy trail⟩

theorem Journal.right (a : Journal c0 nexts answer) : u.right answer := by
  induction a with
  | @endAt c0 _ _ stop => exact (cycle c0).2.2.2.1 stop
  | moreAt _ _ _ ih => exact ih

theorem Journal.length (a : Journal c0 nexts answer) : c0.x.debt u = 2*nexts.length := by
  induction a with
  | @endAt c0 _ _ stop =>
    have := drop c0
    simp only [List.length_cons,List.length_nil];omega
  | @moreAt c0 ls0 nexts _ _ _ _ ih =>
    change (after c0).debt u = 2*nexts.length at ih
    have := drop c0
    rw [List.length_cons];omega

theorem Journal.tariff (a : Journal c0 nexts answer) (fee : List (WordOrbit.Invoice F P)→Nat)
    (bound : Nat) (ok : ∀ (b : Rotor.Cursor sc u) ls0, Phase b ls0 → fee ls0 ≤ bound) :
    (nexts.map fee).sum ≤ nexts.length*bound := by
  induction a with
  | endAt ph _ => simpa using ok _ _ ph
  | moreAt ph _ _ ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (ok _ _ ph)

theorem solve_correct (pre : Safe sc u c0.x) (cnt : c0.x.debt u = 2*(n+1)) :
    u.right (solve n c0 cnt) ∧ ∃ nexts,
      Journal c0 nexts (solve n c0 cnt) ∧ nexts.length=n+1 ∧
      (nexts.map List.length).sum ≤ (n+1)*(32*grand u) ∧
      (nexts.map clocks).sum ≤ (n+1)*(32*grand u) ∧
      (nexts.map WordOrbit.covered).sum ≤ (n+1)*(6*grand u) ∧
      (nexts.map exposed).sum ≤ (n+1)*(3*grand u) ∧
      (nexts.map WordOrbit.marked).sum ≤ (n+1)*(3*grand u) := by
  obtain ⟨tx,a⟩ := solveJournal pre cnt
  have len : tx.length=n+1 := by have := a.length;omega
  refine ⟨a.right,tx,a,len,?_⟩
  rw [←len]
  exact ⟨a.tariff _ _ (fun _ _ h => h.bound.1),a.tariff _ _ (fun _ _ h => h.bound.2.1),
    a.tariff _ _ (fun _ _ h => h.bound.2.2.1),a.tariff _ _ (fun _ _ h => h.bound.2.2.2.1),
    a.tariff _ _ (fun _ _ h => h.bound.2.2.2.2)⟩

#print axioms Phase.prefix
#print axioms solve_correct
end Source
end WordRelative
