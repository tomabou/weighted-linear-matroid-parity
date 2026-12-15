import WordSourceAll
import WordPriceRun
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

open Reopen Reopen.Gauge Reopen.Gauge.Mixed
variable {T : TensorBlocks.Table} {x y : Sheet F P} {D E : PortLedger.Record}
    {go : Rotor.Ready sc u x} {bill : Bill} {n : Nat}
    {c0 : Rotor.Cursor sc u} {inv : List (WordOrbit.Invoice F P)}
namespace Source

/-- Proof-only dispatcher reachability. Credits follow a particular legal
record; the representation need not be valid for unrelated restart seeds. -/
inductive Paid (T : TensorBlocks.Table) (sc : Scalars P) (u : Input F P) :
    Sheet F P → PortLedger.Record → Nat → Prop where
  | start {D : PortLedger.Record} (ok : Good T sc u (boot T sc u))
      (track : Rotor.Tracked u (seed ok).x D) : Paid T sc u (seed ok).x D 0
  | move {x y : Sheet F P} {D E : PortLedger.Record} {n : Nat}
      {go : Rotor.Ready sc u x} {bill : Bill}
      (pre : Paid T sc u x D n) (step : go.step=some y) (p : Rotor.Debit go D y E bill) :
      Paid T sc u y E (n+1)
  | renew {D E : PortLedger.Record} {n : Nat} {c0 : Rotor.Cursor sc u}
      (pre : Paid T sc u (contactAt c0).x D n)
      (busy : 0 < (after c0).debt u)
      (track : Rotor.Tracked u (after c0) E) : Paid T sc u (after c0) E (n+1)

def Reach (T : TensorBlocks.Table) (sc : Scalars P) (u : Input F P) (x : Sheet F P) :=
  ∃ D n, Paid T sc u x D n

theorem Paid.valid (p : Paid T sc u x D n) :
    Rotor.Ready sc u x ∧ Rotor.Tracked u x D ∧ 0 < x.debt u ∧ Safe sc u x := by
  induction p with
  | start ok track => exact ⟨(seed ok).ok,track,(seed ok).busy,ok.2.2.2.2⟩
  | move _ _ bill ih =>
    exact ⟨bill.after,bill.next,by unfold Sheet.debt;rw [bill.basis];exact ih.2.2.1,
      ih.2.2.2.event bill.event⟩
  | @renew _ _ _ c0 _ busy track ih =>
    exact ⟨(cycle c0).2.2.2.2.1,track,busy,ih.2.2.2.restart⟩

theorem rankBelow (ok : Rotor.Ready sc u x) (busy : 0 < x.debt u)
    (track : Rotor.Tracked u x D) : x.valRank u D≤32*grand u :=
  let ⟨_,t⟩ := track; ok.state.limit t busy

def quota (u : Input F P) := 32*grand u+1

theorem Paid.total (p : Paid T sc u x D n) :
    n+x.valRank u D+x.debt u*quota u≤u.m*quota u := by
  induction p with
  | start ok track =>
    have cap := rankBelow (seed ok).ok (seed ok).busy track
    have e : (seed ok).x.debt u + 2=u.m := ok.2.2.1
    rw [←e,Nat.add_mul];unfold quota;omega
  | @move x y _ _ _ _ _ _ _ q ih =>
    have eq : y.debt u=x.debt u := by unfold Sheet.debt;rw [q.basis]
    rw [eq]
    have := q.strict
    omega
  | @renew D E n c0 _ busy track ih =>
    have eq : (contactAt c0).x.debt u = (after c0).debt u+2 := (cycle c0).2.2.1
    have cap := rankBelow (cycle c0).2.2.2.2.1 busy track
    change (after c0).valRank u E≤32*grand u at cap
    rw [eq,Nat.add_mul] at ih
    unfold quota at *
    omega

theorem Reach.start (ok : Good T sc u (boot T sc u)) : Reach T sc u (seed ok).x :=
  let ⟨_,track⟩ := (seed ok).metric; ⟨_,0,Paid.start ok track⟩

theorem Reach.authorized (q : Reach T sc u x) :
    Rotor.Ready sc u x ∧ 0 < x.debt u ∧ Safe sc u x ∧ ∃ D,Rotor.Tracked u x D := by
  obtain ⟨_,_,p⟩ := q
  obtain ⟨g,t,b,a⟩ := p.valid
  exact ⟨g,b,a,_,t⟩

/-- A machine transition may come with another receipt. Stepping from the
saved credit state gives exactly the same successor sheet, so the proof
does not splice unrelated rank accounts. -/
theorem Reach.move (q : Reach T sc u x) (e : go.step=some y) : Reach T sc u y := by
  obtain ⟨D,n,p⟩ := q
  obtain ⟨_,t,b,_⟩ := p.valid
  rcases WordAudit.nextOrStop go t b with ⟨off,_⟩|⟨z,E,c,r,step,paid,_⟩
  · rw [e] at off;contradiction
  cases Option.some.inj (step.symm.trans e)
  exact ⟨E,_,p.move step paid⟩

theorem Reach.renew (q : Reach T sc u (contactAt c0).x) (busy : 0 < (after c0).debt u) :
    Reach T sc u (after c0) := by
  obtain ⟨D,n,p⟩ := q
  obtain ⟨E,t⟩ := (cycle c0).2.2.2.2.2
  exact ⟨E,_,p.renew busy t⟩

theorem Reach.each (q : Reach T sc u c0.x) (n : Nat) : Reach T sc u (run n c0).x := by
  induction n generalizing c0 with
  | zero => exact q
  | succ n ih =>
    cases e : c0.ok.step with
    | none => rw [halted _ _ e];exact q
    | some y =>
      rw [front _ _ e]
      exact ih (c0:=more c0 e) (q.move e)

theorem Paid.asRun (p : Paid T sc u x D n) (ok : Good T sc u (Source.boot T sc u)) :
    WordSize.Run sc u (seed ok).x x n := by
  induction p with
  | start => exact .base
  | move pre _ bill ih => exact ih.debit pre.valid.2.1 pre.valid.2.2.1 bill
  | @renew D E n c0 pre _ track ih =>
    exact ih.renew (cycle c0).1.restart (WordSize.tickets pre.valid.1 pre.valid.2.1)

theorem Reach.asRun (r : Reach T sc u x) (ok : Good T sc u (boot T sc u)) :
    ∃ n, n ≤ u.m*(32*grand u+1) ∧ WordSize.Run sc u (seed ok).x x n := by
  obtain ⟨D,n,p⟩ := r
  have h := p.total
  unfold quota at h
  exact ⟨n,by omega,p.asRun ok⟩

#print axioms Reach.asRun
#print axioms Reach.move
#print axioms Paid.total
#print axioms Reach.each
end Source
end WordRelative
