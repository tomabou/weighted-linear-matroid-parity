import WordGaugeBitmapEmit
import WordGaugeDeckIssue
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
set_option maxRecDepth 7600
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat→Nat} {g : Birth F P}

namespace Tint
open Ordinary WordRelative.Source WordOrbit.Stamp.Color
variable {f₀ : Nat} {codec : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code} {T : TensorBlocks.Table}
    {G : Book P} {s : Frontline F P}
    {e e₁ e₂ : Expr} {x₁ x₂ z₁ z₂ : Int}


namespace Alumni
open Salary.Roster
open WordOrbit.Packed (previous back)
open PortBill (physical)
open Flat (atAxis baseBook fromAxis fromCut)
open Ingest (Same)
variable {c:Cursor sc u} {U:Harvest F P} {B H:File b} {L₀:Nat→Nat→Int} {K R₀ w₀:Nat}
variable {xs:List Nat}

open WordRAM.Native.Low32.Chrono.Tint.Archive (count size)
local notation "totalC" => WordRAM.Native.Low32.Chrono.Tint.Archive.count
local notation "totalT" => WordRAM.Native.Low32.Chrono.Tint.Archive.size
open Ingest (addr sw)
open WordRAM.FieldCPU.Gift (Charged Trail)
open Salary.Carry (turns)
namespace Flag
open PortEpoch.Physical.Sparse (hitCuts expand complete rearrange)
variable {name:Nat→Nat} {col:Bool} {l:Nat}


open WordBootAuxCPU (atPC)
open WordBootGate (save)
open WordRAM.FieldCPU.DonorScan.Deck (read Site Pad)
open WordRAM.FieldCPU.DonorScan.Deck.Bits (loader transfer Stable)
set_option maxHeartbeats 2000000
variable {d₀ M:Nat} {τ:Ordinary.State b f₀}

open WordRAM.FieldCPU.DonorScan.Deck.Issue (cmds len putIx Provides perform frame)
open WordRAM.FieldCPU.DonorScan.Deck (Ink compute)
open WordBootCursor (write write_read write_other)
open WordBootGate (ownEnv captureAt)
open StencilPort (header)
open PortChart (queueBase)
local notation "nodes" => ParityPriceDigits.count
def register (T:TensorBlocks.Table) (u:Input F P):=header T+8+12*physical u.n+3
def limit (T:TensorBlocks.Table) (u:Input F P):=queueBase T u+2*physical u.n


def countE:=Expr.quot (.add realE (.mul (lit 2) (.quot (.reg .terms) (.mul (lit 8) (lit 8))))) (lit 6)
def stemE:=Expr.add (.reg .old) (.mul (lit 12) (.reg .terms))
def posE:=Expr.add stemE (lit 3)
def headE:=Expr.add (.add stemE (lit 8)) countE
structure Aim (ρ:Env b) (T:TensorBlocks.Table) (c:Cursor sc u):Prop extends Plan ρ c where
  head:atReg ρ .old (header T+8:Nat)
  dim:atReg ρ .terms (physical u.n)
  cap:Small b (limit T u)
  low:37≤register T u
  width:u.m≤u.n

theorem countOf (s:Aim ρ T c): Eval h ρ countE (nodes u) 69:=by
  have sm:=s.cap
  have sl:=s.space
  have w:=s.width
  unfold Input.n at w
  have even:=(WordRelative.Source.cycle c).1.restart.present.even
  unfold Small limit queueBase PortChart.flags PortChart.archive physical ParityPriceDigits.count Input.n at sm
  unfold Small at sl
  have l:=Eval.mul (h:=h) (s.literal 8 (by decide)) (s.literal 8 (by decide)) (s.fits (by decide))
  have n:Eval h ρ (.quot (.reg .terms) (.mul (lit 8) (lit 8))) u.n 37:=.quot (var_read s.dim) l
    (by decide) (by unfold physical;omega) (nat_fits (s.wide.down (by unfold physical;omega)))
  have x:=Eval.mul (s.literal 2 (by decide)) n (by unfold Fits Input.n;omega)
  have y:=Eval.add s.real x (by unfold Fits span Input.n;omega)
  exact .quot y (s.literal 6 (by decide)) (by decide)
    (by unfold span Input.n ParityPriceDigits.count;omega)
    (by unfold Fits ParityPriceDigits.count;omega)

theorem stem (s:Aim ρ T c):Eval h ρ stemE (header T+8+12*physical u.n:Nat) 29:=by
  have sm:=s.cap
  unfold Small limit queueBase PortChart.flags PortChart.archive at sm
  have x:=Eval.mul (h:=h) (s.literal 12 (by decide)) (var_read s.dim) (by unfold Fits physical;unfold physical at sm;omega)
  simp only [Int.natCast_add,Int.natCast_mul]
  exact .add (var_read s.head) x (by unfold Fits physical;unfold physical at sm;omega)
theorem pos (s:Aim ρ T c):Eval h ρ posE (register T u) 37:=by
  have sm:=s.cap
  unfold Small limit queueBase PortChart.flags PortChart.archive physical at sm
  rw [register,Int.natCast_add]
  exact .add (stem s) (s.literal 3 (by decide)) (by unfold Fits physical;omega)
theorem head (s:Aim ρ T c):Eval h ρ headE (queueBase T u) 117:=by
  have sm:=s.cap
  unfold Small limit queueBase PortChart.flags PortChart.archive physical at sm
  have j:=Eval.add (h:=h) (stem s) (s.literal 8 (by decide)) (by unfold Fits physical;omega)
  have k:=Eval.add j (countOf s) (by unfold Fits physical;omega)
  rw [show ((header T+8+12*physical u.n:Nat):Int)+8+↑(nodes u)=queueBase T u by
    unfold queueBase PortChart.flags PortChart.archive physical;omega] at k
  exact k

#print axioms head

end Flag
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
