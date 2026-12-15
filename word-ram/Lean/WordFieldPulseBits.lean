import WordFieldPulseRead
namespace WordRAM.FieldCPU.Pulse
open Lean.Grind ParityCode PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open ParityBud (ends)
open ForestLine.Executable
open PortController (grand)
set_option linter.unusedSimpArgs false
open ParityPriceRead (Enc)
open PortEpoch.Physical (keys armKeys)
open PortEpoch.Physical.Sparse (raw raw_iff selectedReal reals)
open PortChart.Exit.Reopen.Gauge (Docket)
open ParityShieldPort (depth)
open Reopen (H)
set_option maxRecDepth 6600
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w : Books P} {h : Harvest F P}
  {v : Harvest.Present sc u s w} {routes storage : Nat→List Nat}
  {i j b r k : Nat} {xs ys B : List Nat} {x : Sheet F P}

open WordOrbit

def even (n : Int) : Bool := decide (0<n ∨ n< -1)
def odd (n : Int) : Bool := decide (n<0 ∨ 1<n)

theorem bits {L C : List Nat}
    (shape : ParityDefect.single B (ParityCode.pair j)=true → 2*j+1∉B)
    (unchanged : ParityDefect.single C (ParityCode.pair j)=true →
      (2*j∈C ↔ 2*j∈B) ∧ (2*j+1∈C ↔ 2*j+1∈B))
    (e : 2*j∈C ↔ (2*j∈B ∧ 2*j∉L) ∨ (2*j∉B ∧ 2*j∈L))
    (o : 2*j+1∈C ↔ (2*j+1∈B ∧ 2*j+1∉L) ∨ (2*j+1∉B ∧ 2*j+1∈L)) :
    (2*j∈L ↔ even (-digit B L j)=true) ∧
    (2*j+1∈L ↔ odd (-digit B L j)=true) := by
  by_cases e₁ : 2*j∈B <;> by_cases e₂ : 2*j+1∈B <;>
    by_cases l₁ : 2*j∈L <;> by_cases l₂ : 2*j+1∈L <;>
    simp [digit,unit,ParityGrowth.sign,ParityDefect.single,ParityCode.pair,e,o,e₁,e₂,l₁,l₂] at shape unchanged ⊢ <;>
    decide

theorem toggle (a : PortChart.Exit.RoundState.Rotor.Ready sc u x) (c : Contact x)
    (real : i∈ends (graph u)) :
    i∈x.harvest.board.B' ↔
      (i∈x.line.desk.shelf.B ∧ i∉reals sc u x.harvest) ∨
      (i∉x.line.desk.shelf.B ∧ i∈reals sc u x.harvest) := by
  have live:= (WordAudit.renewal a c).restart.contact
  have key:= (PortEpoch.Physical.Sparse.request live a.state.prior.main rfl).1
  have bare:= live.phase.base.bareBit real
  rw [Terminal.taken live real,←key.mem_iff,List.mem_filter, PortEpoch.Physical.Sparse.raw,decide_eq_true_eq,and_iff_left real]
  rw [bare];rfl

theorem both (a : PortChart.Exit.RoundState.Rotor.Ready sc u x) (c : Contact x)
    (lt : j<grand u) :
    (2*j∈reals sc u x.harvest ↔ even (delta sc u x j)=true) ∧
    (2*j+1∈reals sc u x.harvest ↔ odd (delta sc u x j)=true) := by
  have live:= (WordAudit.renewal a c).restart.contact
  have m : ParityCode.pair j∈graph u:= PortLaunch.fullPair a.state.even lt
  obtain ⟨r,l⟩:=bothEnds m
  exact bits (fun h=>(live.roots _ m h).1)
    (fun h=>⟨(live.unchanged m h (Or.inl rfl)).1,(live.unchanged m h (Or.inr rfl)).1⟩)
    (toggle a c r) (toggle a c l)

#print axioms both
end WordRAM.FieldCPU.Pulse
