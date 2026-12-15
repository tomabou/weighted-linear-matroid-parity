import WordAuditLift
import WordSurfaceLedger
import WordFlux
/-! Shared deterministic trajectory for sparse price patches and
reconstruction. Counts are event/label slots, not instruction counts. -/
namespace WordOrbit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}
open ParityGuard (Role move)
open ParityShieldPort (depth)
open ParityProgressWitness (height)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
variable {s : Frontline F P} {w : Books P} {i j k d : Nat} {C δ : Lex P}

open WordAudit (Issued Tick Trace)
variable {ts : List (Tick F P)}

structure Invoice (F P : Type) where
  patch : Slip
  tick : Tick F P
  amount : Lex P

variable {ls : List (Invoice F P)}

inductive Chain : {x : Sheet F P} → Ready sc u x → Record →
    Sheet F P → Record → List Bill → List (Tick F P) → List (Invoice F P) → Prop where
  | stop {x : Sheet F P} {a : Ready sc u x} {D : Record}
      (off : a.step=none) (hit : Contact x) : Chain a D x D [] [] []
  | cons {x : Sheet F P} {a : Ready sc u x} {D : Record}
      {y z : Sheet F P} {E G : Record} {b : Bill} {bs : List Bill}
      {r : Tick F P} {ts : List (Tick F P)} {m : Slip} {ls : List (Invoice F P)} {δ : Lex P}
      (step : a.step=some y) (paid : Debit a D y E b)
      (issued : Issued u x b D E r)
      (act : Actual sc u x y b m)
      (fee : reward D+2*m.hide.length≤reward E)
      (price : Flux x y b δ)
      (rest : Chain paid.after E z G bs ts ls) :
      Chain a D z G (b::bs) (r::ts) (⟨m,r,δ⟩::ls)

theorem collect (p : Trace a D y E bs ts) : ∃ ls, Chain a D y E bs ts ls := by
  induction p with
  | done off hit => exact ⟨_,.stop off hit⟩
  | next step paid issued _ ih =>
    obtain ⟨ls,rest⟩ := ih
    obtain ⟨m,h,f⟩ := slip paid
    obtain ⟨δ,j⟩ := flux paid
    exact ⟨_,.cons step paid issued h f j rest⟩

theorem Chain.accounts (p : Chain a D y E bs ts ls) :
    Trace a D y E bs ts ∧ Ledger a D y E bs (ls.map Invoice.patch) ∧
    ls.map Invoice.tick=ts := by
  induction p with
  | stop off hit => exact ⟨.done off hit,.nil,rfl⟩
  | cons step paid issued act fee _ _ ih =>
    exact ⟨.next step paid issued ih.1,.cons paid act fee ih.2.1,by rw [List.map_cons,ih.2.2]⟩

def covered (ls : List (Invoice F P)) :=
  ((ls.map Invoice.patch).flatMap Slip.hide).length
def exposed (ls : List (Invoice F P)) :=
  ((ls.map Invoice.tick).flatMap Tick.units).length
def marked (ls : List (Invoice F P)) :=
  ((ls.map Invoice.tick).flatMap Tick.children).length
def clocks (ls : List (Invoice F P)) :=
  ((ls.map Invoice.patch).map Slip.tick).sum

theorem Chain.bounds (p : Chain a D y E bs ts ls) (track : Tracked u x D) (busy : 0<x.debt u) :
    ls.length≤32*grand u ∧ clocks ls≤32*grand u ∧ covered ls≤6*grand u ∧
    exposed ls≤3*grand u ∧ marked ls≤3*grand u := by
  obtain ⟨trace,ledger,eq⟩ := p.accounts
  obtain ⟨steps,rate,hide,_⟩ := ledger.bound track busy
  obtain ⟨_,act⟩ := track
  have d := act.hist.bound
  obtain ⟨_,c,e⟩ := trace.counts
  rw [List.length_map] at steps
  unfold exposed marked
  rw [eq]
  exact ⟨steps,rate,hide,by omega,by omega⟩

#print axioms collect
#print axioms Chain.bounds
end WordOrbit
