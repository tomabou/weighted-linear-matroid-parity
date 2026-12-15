import WordGaugeDepthRun
namespace WordRAM.Native.Low32.Flat
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open Reopen Reopen.Gauge
open PortController (span)
open WordRelative.Source
open Ingest (dir)
open Ordinary
set_option linter.unusedSectionVars false
set_option maxRecDepth 7400
set_option maxHeartbeats 2600000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {w : Books P} {r t i j b n : Nat}
  {c : Cursor sc u} {T : TensorBlocks.Table}
  {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {file : File b} {code : List Code}


theorem due (a : Ready sc u (after c)) (hj : j<(baseBook c).cs.length) :
    (baseBook c).q (fromCut c j) =
      (after c).book.p (span u+2*j)+(after c).book.p (span u+2*j+1) := by
  have mk : j∈(after c).book.cs := by
    rw [(WordOrbit.Packed.renew c).1,List.mem_range,show (after c).book.cs.length=(baseBook c).cs.length
      from List.length_map _]
    exact hj
  have pay:=a.state.mounted.st.escrow.due j mk
  rw [(WordOrbit.Packed.renew c).2 _ mk] at pay
  exact pay.symm

theorem Addressed.combine {h : Mem b} (m : Addressed c h r) (a : Ready sc u (after c))
    (hj : j<(baseBook c).cs.length) :
    ∃p, Handle r j p ∧ get h .gram 1 (r+2*j+1) 0=p ∧
      dep c r (r+2*j+1) = dep c r p +
        ((after c).book.p (span u+2*j)+(after c).book.p (span u+2*j+1)) ∧
      get h .gram 1 (r+2*j) 0=dir (span u+2*j) ∧
      get h .gram 1 (r+2*j) 1=dir (span u+2*j+1) := by
  have lt:j<(after c).book.cs.length := by
    rw [show (after c).book.cs.length=(baseBook c).cs.length from List.length_map _]
    exact hj
  rw [←due a hj]
  exact m.edge _ lt

#print axioms Addressed.combine
end WordRAM.Native.Low32.Flat
