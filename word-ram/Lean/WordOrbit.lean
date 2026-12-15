import PortChartRoundEvent
/-! A finite chronology of real signed receipts. A path may also
contain physical fresh-name choices; `Driven` below restricts it to
the logical deterministic dispatcher. -/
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

inductive Path : {x : Sheet F P} → Ready sc u x → Record →
    Sheet F P → Record → List Bill → Prop where
  | nil {x : Sheet F P} {a : Ready sc u x} {D : Record} : Path a D x D []
  | cons {x : Sheet F P} {a : Ready sc u x} {D : Record} {y z : Sheet F P} {E G : Record} {b : Bill} {bs : List Bill}
      (paid : Debit a D y E b) (rest : Path paid.after E z G bs) :
      Path a D z G (b::bs)

theorem Path.account (p : Path a D y E bs) :
    bs.length+y.valRank u E≤x.valRank u D ∧
    (bs.map Bill.kids).sum + dust E ≤ dust D ∧
    (bs.map Bill.releases).sum + removals D = removals E ∧
    (bs.map Bill.hot).sum + issuances D ≤ issuances E ∧
    (bs.map Bill.ticks).sum+(bs.map Bill.edits).sum=bs.length := by
  induction p with
  | nil => simp
  | @cons x a D y z E G b bs paid rest ih =>
    have h : b.ticks+b.edits=1 := by cases paid.event <;> rfl
    have strict := paid.strict
    have kids := paid.children
    have drops := paid.retires
    have born := paid.created
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

theorem Path.totals (p : Path a D y E bs) (track : Tracked u x D) (busy : 0<x.debt u) :
    bs.length≤32*grand u ∧ (bs.map Bill.kids).sum≤3*grand u := by
  obtain ⟨tag,act⟩ := track
  have rank : x.valRank u D≤32*grand u := a.state.limit act busy
  have dust := act.hist.bound
  have acc := p.account
  omega

theorem Path.last (p : Path a D y E bs) (track : Tracked u x D) :
    Ready sc u y ∧ Tracked u y E ∧ y.debt u=x.debt u := by
  induction p with
  | @nil x a D => exact ⟨a,track,rfl⟩
  | cons paid rest ih =>
    obtain ⟨ok,st,eq⟩ := ih paid.next
    exact ⟨ok,st,eq.trans (by unfold Sheet.debt;rw [paid.basis])⟩

inductive Driven : {x : Sheet F P} → Ready sc u x → Record →
    Sheet F P → Record → List Bill → Prop where
  | done {x : Sheet F P} {a : Ready sc u x} {D : Record} (stop : a.step=none) : Driven a D x D []
  | next {x : Sheet F P} {a : Ready sc u x} {D : Record} {y z : Sheet F P} {E G : Record} {b : Bill} {bs : List Bill}
      (step : a.step=some y) (paid : Debit a D y E b) (rest : Driven paid.after E z G bs) :
      Driven a D z G (b::bs)

theorem Driven.path (p : Driven a D y E bs) : Path a D y E bs := by
  induction p with
  | done => exact .nil
  | next _ paid _ ih => exact .cons paid ih

def Contact (y : Sheet F P) := y.line.next=none ∧ ∃ i j, y.line.desk.meet=some (i,j)

theorem one (a : Ready sc u x) (track : Tracked u x D) (busy : 0<x.debt u) :
    (a.step=none ∧ Contact x) ∨ ∃ y E b, a.step=some y ∧ Debit a D y E b := by
  obtain ⟨tag,act⟩ := track
  cases next : x.line.next with
  | some w =>
    obtain ⟨E,p⟩ := a.edited act next
    exact .inr ⟨_,E,_,a.stepEdit next,p⟩
  | none =>
    cases meet : x.line.desk.meet with
    | some pair =>
      obtain ⟨i,j⟩ := pair
      exact .inl ⟨a.stepDone next meet,next,i,j,meet⟩
    | none => exact .inr (a.readClock act (a.silence next meet) next busy)

theorem complete (a : Ready sc u x) (track : Tracked u x D) (busy : 0<x.debt u) :
    ∃ y E bs, Driven a D y E bs ∧ Contact y := by
  suffices aux : ∀ n, x.valRank u D≤n → ∃ y E bs, Driven a D y E bs ∧ Contact y from
    aux _ (Nat.le_refl _)
  intro n
  induction n generalizing x D with
  | zero =>
    intro h
    rcases one a track busy with ⟨stop,cut⟩|⟨w,J,t,_,paid⟩
    · exact ⟨_,_,_,.done stop,cut⟩
    have := paid.strict
    omega
  | succ n ih =>
    intro h
    rcases one a track busy with ⟨stop,cut⟩|⟨w,J,t,step,paid⟩
    · exact ⟨_,_,_,.done stop,cut⟩
    have b : 0<w.debt u := by unfold Sheet.debt;rw [paid.basis];exact busy
    obtain ⟨y,E,bs,tail,cut⟩ := ih paid.after paid.next b (by have := paid.strict;omega)
    exact ⟨y,E,_,.next step paid tail,cut⟩

#print axioms Path.totals
#print axioms complete
end WordOrbit
