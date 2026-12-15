import WordPriceScale
import WordRelativeEvent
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


def Tether (π : Axis (Lex P)) (S : Nat) (u : Input F P) (s : Frontline F P) :=
  ∀ e∈graph u, single s.desk.shelf.B e=true →
    ∀ i, i=e.1 ∨ i=e.2 → π.Whole S (s.desk.s.g.h i - s.desk.s.origin)

theorem Tether.debit (tr : Rotor.Debit go D y E bill) (p : Tether π S u x.line) :
    Tether π S u y.line := by
  obtain ⟨δ,m⟩ := WordRelative.event tr.event
  intro e me one i mi
  rw [tr.basis] at one
  have pos := go.state.present.speaking me one i mi
  rw [m.origin,m.plus i pos,show x.line.desk.s.g.h i-δ-(x.line.desk.s.origin-δ) =
    x.line.desk.s.g.h i-x.line.desk.s.origin by grind only]
  exact p _ me one _ mi

theorem Tether.path (tr : WordOrbit.Path go D y E bs) (p : Tether π S u x.line) :
    Tether π S u y.line := by
  induction tr with
  | nil => exact p
  | cons tr _ ih => exact ih (p.debit tr)

theorem Tether.reenter (r : x.harvest.Restart sc u x.routes) (p : Tether π S u x.line) :
    Tether π S u (x.reenter sc u).line := by
  have ready := Compact.ready r
  have old := Compact.Indexed.station r.present.base r.present.even
  intro e me one i mi
  change π.Whole S ((Compact.next u x.harvest x.routes).desk.s.g.h i-x.line.desk.s.origin)
  rw [ready.present.preserved me one mi]
  have after : single x.harvest.board.B' e=true := by
    change single (Reopen.Gauge.Heritage.post x.harvest x.routes).B e=true at one
    rwa [r.exactB] at one
  have mem := ParityTight.ends_iff.mpr ⟨e,me,mi⟩
  have fixed := (old.fixedReal r.present.even).back mem
  change π.Whole S ((reserve x.harvest.board).p
    ((Compact.axis (span u) (reserve x.harvest.board)).get i) - x.line.desk.s.origin)
  rw [fixed]
  change π.Whole S (x.harvest.board.signed i-x.line.desk.s.origin)
  rw [(r.contact.unchanged me after mi).2]
  exact p _ me (r.contact.leftover me after).1 _ mi

open PortChart PortEvent ParityMachine ParityRectRun
theorem Seed.tether {job : Job F P} {table : TensorBlocks.Table} {program : Cmd}
    {out : Ctrl F P} (a : Seed π S job)
    (ok : PortWeighted.Started table program job out) :
    Tether π S job.u (PortLaunch.frontline job.u job.sc table out) := by
  have start : Harvest.Present job.sc job.u (PortLaunch.frontline job.u job.sc table out)
      (initial job.u out) := ⟨(stationStart ok).1,fun _ _ _ => rfl,job.even⟩
  intro e m one i mi
  have pos := start.speaking m one i mi
  change (PortLaunch.load job.u job.sc out).g.role i=.plus at pos
  have cap := PortLaunch.visible ok.fresh.signed pos
  rw [PortLaunch.roleRead ok.fresh.signed] at pos
  change π.Whole S (PortLaunch.read job.u out i - -PortLaunch.signedTime job.u job.sc out)
  rw [PortLaunch.readExact ok.fresh.signed cap,PortLaunch.exactTime ok.fresh.signed,
    PortLaunch.priceMark job pos]
  obtain ⟨r,live,_,place⟩ := PortLaunch.actual job pos
  have k := PortController.launchIndex job.u job.even r
  have eq : i/2=count job.u+r := by omega
  rw [eq]
  split
  · exact (a.launch _ live).neg
  exact a.launch _ live

#print axioms Tether.reenter
#print axioms Seed.tether
end WordSize

