import WordQuadRestart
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
variable {c0 : Rotor.Cursor sc u}
theorem successor (c0 : Rotor.Cursor sc u) (e : c0.ok.step=some y) :
    Rotor.Ready sc u y ∧ 0<y.debt u ∧ ∃ E, Rotor.Tracked u y E := by
  obtain ⟨D,track⟩ := c0.metric
  rcases WordAudit.nextOrStop c0.ok track c0.busy with ⟨stop,_⟩|⟨z,E,b,r,step,paid,_⟩
  · rw [e] at stop;contradiction
  rw [e] at step
  cases Option.some.inj step
  exact ⟨paid.after,by unfold Sheet.debt;rw [paid.basis];exact c0.busy,E,paid.next⟩

def more (c0 : Rotor.Cursor sc u) (e : c0.ok.step=some y) : Rotor.Cursor sc u :=
  ⟨y,(successor c0 e).1,(successor c0 e).2.1,(successor c0 e).2.2⟩

/-- Fuel is just a static iteration limit. The analytic record and the
analytic rank do not appear as data, nor do costs decide the next move. -/
def run : Nat → Rotor.Cursor sc u → Rotor.Cursor sc u
  | 0, c0 => c0
  | n+1, c0 =>
    match e : c0.ok.step with
    | none => c0
    | some _ => run n (more c0 e)

theorem front (c0 : Rotor.Cursor sc u) (n : Nat) (e : c0.ok.step=some y) :
    run (n+1) c0 = run n (more c0 e) := by
  rw [run];split
  next h => rw [e] at h;contradiction
  next z h => cases Option.some.inj (h.symm.trans e);rfl

theorem halted (c0 : Rotor.Cursor sc u) (n : Nat) (e : c0.ok.step=none) :
    run (n+1) c0 = c0 := by
  rw [run];split
  · rfl
  next z h => rw [e] at h;contradiction

theorem driven {n : Nat} (c0 : Rotor.Cursor sc u)
    (p : WordOrbit.Driven c0.ok D y E bs) (limit : bs.length ≤ n) :
    (run n c0).x = y := by
  induction n generalizing c0 D bs with
  | zero =>
    cases p
    · rfl
    simp at limit
  | succ n ih =>
    cases p with
    | done stop => rw [halted _ _ stop]
    | next step paid rest =>
      rw [front _ _ step]
      exact ih (more c0 step) rest (by simpa only [List.length_cons,Nat.succ_le_succ_iff] using limit)

def contactAt (c0 : Rotor.Cursor sc u) := run (32 * grand u) c0

theorem account (c0 : Rotor.Cursor sc u) (track : Rotor.Tracked u c0.x D) :
    ∃ E bs ts ls0, WordOrbit.Chain c0.ok D (contactAt c0).x E bs ts ls0 := by
  obtain ⟨y,E,bs,ts,t⟩ := WordAudit.start c0.ok track c0.busy
  obtain ⟨ls0,chain⟩ := WordOrbit.collect t
  refine ⟨E,bs,ts,ls0,?_⟩
  rw [show (contactAt c0).x=y from driven c0 t.driven (t.driven.path.totals track c0.busy).1]
  exact chain

theorem renewal (go : Rotor.Ready sc u x) (hit : WordOrbit.Contact x) :
    x.harvest.Renewal sc u x.routes x.pages := by
  obtain ⟨off,i,j,e⟩ := hit
  have diff : x.line.desk.ancestorAt i ≠ x.line.desk.ancestorAt j := by
    intro eq
    simp [Frontline.next,e,eq] at off
  unfold Sheet.harvest
  rw [e]
  exact go.state.cross e diff

theorem cycle (c0 : Rotor.Cursor sc u) :
    let y := (contactAt c0).x
    let z := y.reenter sc u
    y.harvest.Renewal sc u y.routes y.pages ∧
    c0.x.debt u=y.debt u ∧ y.debt u=z.debt u + 2 ∧
    (z.debt u=0 → u.right (y.harvest.result sc u)) ∧
    Rotor.Ready sc u z ∧ ∃ E, Rotor.Tracked u z E := by
  obtain ⟨D,track⟩ := c0.metric
  obtain ⟨E,bs,ts,ls0,p⟩ := account c0 track
  have t := p.accounts.1
  obtain ⟨a,⟨label,active⟩,same⟩ := t.driven.path.last track
  have r := renewal a t.contact
  have h := r.compact
  exact ⟨r,same.symm,h.drop,h.terminal,⟨h.state,.inl h.ready.direct.paid⟩,
    reset (grand u) E.last,_,Chronicle.launch (active.hist.place.restart r.restart)
      active.hist.valid.final⟩

#print axioms account
#print axioms cycle
end Source
end WordRelative
