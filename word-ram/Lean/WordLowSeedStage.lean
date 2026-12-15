import WordLowSeedEntry
import WordBootScanInit
import WordBootWinner
namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {P F : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} 
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}



namespace Seed.Gate.Serial.Attach
open PortController (span totalColumns loc)
open WordBootAuxCPU (atPC)
open WordBootGate (sample save)
open WordBootCursor (write write_read write_other)
open WordBootWinner (WinnerAt)
open ParityPriceDigits (count)
variable {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {file : File b} {code : List Code}
    {p q B : Nat} {x : Ctrl F P} {T : TensorBlocks.Table} {d : PortPivot.Bid}

def width : Expr := .add (.reg .width) (.reg .blocks)
def enter : List Code :=
  [.lit .labels 1, .lit .scale (-1),
   .capture .seen (.reg 30),.capture .hit (.reg 31),.capture .blk (.reg 32),
   .capture .width (.reg 4),.capture .blocks (.reg 0),
   .compute false .inner (.add width (.reg .labels)),
   .compute false .ti (.add (.add width width) (.reg .labels)),
   .ordinary (.mov (.reg 40) (.reg 6))]
def leave : List Code :=
  [.ordinary (.mov (.reg 1) (.reg 4)),.ordinary (.mov (.reg 4) (.reg 5)),
   .ordinary (.mov (.reg 6) (.reg 40)),.ordinary (.lit (.reg 2) 0),
   .ordinary (.lit (.reg 8) 0),.ordinary (.lit (.reg 11) 0),.ordinary (.lit (.reg 12) 0),
   .lit .outer 1]
def stage (p : Nat) := enter ++ WordBootScanInit.code ++ full (p+18) ++ leave
theorem length (p : Nat) : (stage p).length=61 := rfl

end Seed.Gate.Serial.Attach
end WordRAM.Native.Low32

