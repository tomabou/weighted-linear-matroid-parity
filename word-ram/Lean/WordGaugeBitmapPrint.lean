import WordGaugeBitmapLogical
import WordGaugeBitmapCool
import WordThreadHold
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


def second (T:TensorBlocks.Table) (n:Nat) (logical:Bool) :List Code:=
  warm T ++ (activate (n+2) ++ (output logical (n+33) ++ cool))
theorem secondLength (T:TensorBlocks.Table) (n:Nat) (logical:Bool):(second T n logical).length=64:=by
  cases logical <;>rfl
structure Issued (σ τ:Ordinary.State b f₀) (T:TensorBlocks.Table) (c:Cursor sc u)
    (name:Nat→Nat):Prop where
  mark:Printed τ c name (queueBase T u)
  count:read τ (register T u)=nodes u
  keep:∀i,Small b i→(i<27∨36<i)→i≠register T u→(i<queueBase T u∨limit T u≤i)→ read τ i=read σ i
  data:τ.data=σ.data
  out:τ.out=σ.out

theorem printFlags (legal:u.Legal) (w:Charged c B B L₀ R₀ w₀ K)
    (a:Saved B.env file.env c) (s:Panels file.main c name)
    (same:Decode.Pad B.main file.main) (aux:file.aux=B.aux)
    (cap:Small b (limit T u)) (loc:Site prog b n (second T n logical)):
    ∃τ Y j,Run codec I prog (atPC σ file n) (.step (atPC τ Y (n+64))) j ∧
        j≤13+activeFee T u+emitFee c ∧ Issued σ τ T c (address logical name) ∧
        Intact B Y ∧ Panels Y.main c name:=by
  have o:Site prog b (n+33) (output logical (n+33) ++ cool):=loc.right.right
  have last:Site prog b (n+61) cool:=by
    have e:=o.right;rw [outputLength] at e;exact e
  obtain ⟨A,one,v,p,z,g,d⟩:=warming (codec:=codec) (I:=I) (σ:=σ) a legal cap loc.left
  obtain ⟨η,i,two,l₁,l₂,l₃,l₄,l₅,l₆,d₁,o₁,f₁⟩:=place (codec:=codec) (I:=I) (σ:=σ) p z loc.right.left
  have lt:register T u<queueBase T u:=by unfold register queueBase PortChart.flags PortChart.archive physical;omega
  have lo:=p.low
  obtain ⟨τ,L,k,three,r,fr,e,f₂⟩:=dual (codec:=codec) (I:=I) logical p.toPlan
    (show Panels A.main c name by rw [g];exact s) o.left l₁ l₂ l₃ l₄ (by omega) cap
  have done:Saved B.env L.env c:=v.keep (fun r _ _ h m=>(e.2.2 r m h).symm)
  have main:L.main=file.main:=e.1.symm.trans g
  obtain ⟨Y,four,f,hmain⟩:=cooling (codec:=codec) (I:=I) (σ:=τ) done w.reg.blk w.reg.fixed
    (by rw [main];exact same) (e.2.1.symm.trans (d.trans aux)) last
  refine ⟨_,_,_,one.append (two.append (three.append four)),by omega,
    ⟨r,?_,?_,fr.data.trans d₁,fr.out.trans o₁⟩,f,?_⟩
  · have ky:=cap.down (show register T u≤limit T u by unfold limit;omega)
    exact (fr.other _ ky (by omega) (.inl lt)).trans l₅
  · intro i si a b d
    exact (fr.other _ si (by omega) d).trans (l₆ _ si a b)
  rw [hmain,main];exact s
#print axioms printFlags

end Flag
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
