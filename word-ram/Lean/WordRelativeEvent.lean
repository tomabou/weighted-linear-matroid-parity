import WordRelativeRelease
import WordForest25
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

variable {x y : Sheet F P} {D E : PortLedger.Record} {bill : Bill}
  {go : Rotor.Ready sc u x}

theorem stationary {s z : Book P} (org : z.origin=s.origin)
    (eq : ∀ i, s.g.role i=.plus → z.g.h i=s.g.h i) : Moves s z 0 :=
  ⟨by rw [org]; grind,fun i m => by rw [eq i m];grind⟩

theorem responded (st : Station sc u s w)
    (fr : s.desk.shelf.Fresh (s.desk.tag c t d)) (ev : Response) :
    Moves s.desk.s (ev.apply s.desk c t d).s 0 := by
  cases ev with
  | scrub | swing => exact stationary rfl (fun _ _ => rfl)
  | fuse => exact stationary rfl (fun _ pos => (Book.oldAxis fr (st.armed.ready.live.live pos)).1)

theorem edit (base : Station sc u s w) (step : s.next=some z) :
    Moves s.desk.s z.desk.s 0 := by
  unfold Frontline.next at step
  cases m : s.desk.meet with
  | none =>
    rw [m] at step
    cases e : s.desk.discover with
    | none => simp [e] at step
    | some ij =>
      obtain ⟨i,j⟩ := ij
      simp only [e,Option.some.injEq] at step
      subst z
      exact stationary rfl (fun _ _ => rfl)
  | some ij =>
    obtain ⟨i,j⟩ := ij
    rw [m] at step
    by_cases eq : s.desk.ancestorAt i=s.desk.ancestorAt j
    · simp only [ite_eq_left eq,Option.some.injEq] at step
      subst z
      exact responded base (s.desk.fresh _) (s.desk.route s.mark (s.desk.indexedFork i j))
    simp [eq] at step

theorem event (tr : Rotor.Event go D y E bill) :
    ∃ δ, Moves x.line.desk.s y.line.desk.s δ := by
  have st := go.state.mounted.st
  cases tr with
  | edit e _ => exact ⟨0,edit st e⟩
  | @join i j t d _ _ _ fr _ =>
    exact ⟨0,responded st fr (x.line.desk.route x.line.mark (x.line.desk.indexedFork i j))⟩
  | rise => exact ⟨0,stationary rfl (fun _ _ => rfl)⟩
  | @pulse δ _ trail _ _ =>
    have tick : Moves x.pre.line.desk.s (x.pre.shift δ).line.desk.s δ :=
      ⟨rfl,fun _ pos => Book.bumpSend pos⟩
    rw [trail.structural.1] at tick
    exact ⟨δ,tick⟩
  | @release δ _ _ _ _ _ _ _ trail _ same names evt _ old _ =>
    have hold := release old evt same names
    rw [trail.structural.1] at hold
    exact ⟨δ,hold⟩

open WordForest25

noncomputable def values (sc : Scalars P) (s : Book P) (o : Nat→Int) (x : s.Sender) :=
  height sc s o x.val

theorem catalogue {s : Book P} (h : s.Catalogue sc) (o : Nat→Int) :
    VectorStep h.tree (values sc s o) o :=
  ⟨root h o,child h o⟩

noncomputable def forest (h : Rotor.Ready sc u x) := h.state.mounted.st.armed.ready.live.book.tree

theorem debit (tr : Rotor.Debit go D y E bill) (o amount : Nat→Int) :
    let v := values sc x.line.desk.s o
    let o' := fun i => o i - amount i
    let v' := values sc y.line.desk.s o'
    VectorStep (forest go) v o ∧ VectorStep (forest tr.after) v' o' ∧
    ∀ i (old : x.line.desk.s.g.role i=.plus) (now : y.line.desk.s.g.role i=.plus) j,
      v' ⟨i,now⟩ j = v ⟨i,old⟩ j - amount j := by
  obtain ⟨δ,m⟩ := event tr.event
  have ls := tr.after.state.folios.correspon.labels.trans go.state.folios.correspon.labels.symm
  exact ⟨catalogue _ _,catalogue _ _,fun i old _ => move sc ls m.origin (m.plus i old) o amount⟩

#print axioms event
#print axioms catalogue
#print axioms debit
end WordRelative
