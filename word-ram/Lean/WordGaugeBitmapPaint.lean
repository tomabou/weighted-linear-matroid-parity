import WordGaugeBitmapTwice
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
open WordRAM.Native.Consult (Display lowerDisplay)
open StencilStartup (directory)
open StencilRelink (Buffer)
open RollCode (Tape pack)
open WordRAM.FieldCPU (state Start)
open WordRAM.FieldCPU.Arena (Shown liftTape)
variable {ctrl:Ctrl F P} {X:RollCode.Tape F} {S:FiveStore.Store F} {Z:File b}
   {front back:List Code} {logical:Bool} {fuel top:Nat}
open WordRAM.FieldCPU

open WordRAM.FieldCPU.DonorScan (stateIndex)
open WordRAM.FieldCPU.Gift.Restore (raiseDir)

namespace Fresh
def afterWrite (T:TensorBlocks.Table) (front:List Code):List Code:=
   front++guardCode T++second T (front.length+6)
theorem afterLen (T:TensorBlocks.Table) (front:List Code):
    (afterWrite T front).length=front.length+70:=by
  rw [afterWrite,List.length_append,secondLength,List.length_append];rfl

def charge (T:TensorBlocks.Table) (c:Cursor sc u):=
    43+activeFee T u+emitFee c

theorem marked (X:RollCode.Tape F) (p:Printed τ c (queueBase T u))
    (cap:Small b (limit T u)):
    PortBitmap.Marked (physical u.n) (queueBase T u)
      ((src c).board.X++(src c).board.C) ((src c).board.Y++(src c).board.T) (liftTape X τ):=by
  have read' (i:Nat) (l:i≤limit T u):(liftTape X τ).ix i=read τ i:=ite_eq_left (cap.down l)
  constructor
  · intro i hi
    rw [read' _ (by unfold limit;omega),p.row _ hi]
    by_cases e:i∈(src c).board.X <;>simp [bitAt,both,axes,extra,e]
  intro i hi
  rw [read' _ (by unfold limit;omega),p.col _ hi]
  by_cases e:i∈(src c).board.Y <;>simp [bitAt,both,axes,extra,e]


theorem painted (front back:List Code) (legal:u.Legal) (re:Reach T sc u (contactAt c).x)
    (w:Charged c B B L₀ R₀ w₀ K) (s:Panels B.main c name)
    (here:read σ 16=grand u) (phys:read σ (header T)=physical u.n)
    (cap:Small b (limit T u)) (sp:Small b (front.length+70)):
    ∃τ Y j,Run codec I (afterWrite T front++back) (atPC σ B front.length)
        (.step (atPC τ Y (front.length+70))) j ∧ j≤charge T c ∧ Issued σ τ T c ∧
      Intact B Y ∧ Y.main=B.main:=by
  let pre:=front++guardCode T
  let tail:=second T (front.length+6)
  obtain ⟨A,run,v,e,g⟩:=guardPrice (codec:=codec) (I:=I) (T:=T) front (tail++back) (sp.down (by omega)) w here phys
  rw [←List.append_assoc] at run
  have site:Site (afterWrite T front++back) b (front.length+6) tail:=by
    refine ⟨by rw [show tail.length=64 from secondLength ..];exact sp,fun i hi=>?_⟩
    have size:pre.length=front.length+6:=by unfold pre;rw [List.length_append];rfl
    rw [←size];exact WordBootCell.embedded pre tail back i hi
  have same:Decode.Pad B.main A.main:=by rw [e];exact ⟨fun _ _ _ _ _ _=>rfl,fun _ _=>rfl⟩
  obtain ⟨τ,Y,j,a,cost,p,f,h⟩:=printFlags (codec:=codec) (I:=I) (σ:=σ) legal re w v
    (show Panels A.main c name by rw [e];exact s) same g cap site
  exact ⟨_,_,_,run.append a,by unfold charge;omega,p,f,h.trans e⟩
#print axioms painted
#print axioms marked
end Fresh

end Flag
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
