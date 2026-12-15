import WordGaugeBitmapGuard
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

def warm (T:TensorBlocks.Table):List Code:=[.lit .old (header T+8:Nat),.compute false .hit .zero]
def cool:List Code:=[.compute false .old (.reg .seen),.compute false .hit (.reg .outer),
     .compute false .blk .zero]

theorem warming (a:Saved B.env file.env c) (legal:u.Legal) (cap:Small b (limit T u))
    (loc:Site prog b n (warm T)):
    ∃Y,Run codec I prog (atPC σ file n) (.step (atPC σ Y (n+2))) 4 ∧
       Saved B.env Y.env c ∧ Aim Y.env T c ∧ Y.env .hit=word b 0 ∧ Y.main=file.main ∧ Y.aux=file.aux:=by
  have sz:=cap.down (show header T+8≤limit T u by unfold limit queueBase PortChart.flags PortChart.archive;omega)
  let x:=save file .old (header T+8:Nat)
  let y:=save x .hit 0
  have first:=WordBootWeightInit.litAt (C:=codec) (I:=I) (σ:=σ) (H:=file) (dst:=.old)
    (loc.cap.down (show n≤n+2 by omega)) (loc.line 0 (show 0<2 by decide)) (nat_fits sz)
  have second:=compute (C:=codec) (I:=I) (σ:=σ) (H:=x) (dst:=.hit)
    (loc.cap.down (show n+1≤n+2 by omega)) (loc.line 1 (show 1<2 by decide)) Eval.zero fits_zero
  have e:Saved B.env y.env c:=a.keep (fun r _ i j _=>by simp [y,x,save,WordRAM.bind,i,j])
  exact ⟨y,.more first (.one second),e,⟨e.toPlan,ownEnv file .old (nat_fits sz),a.dim,cap,
    by have:=legal.1;have:=legal.2.1;unfold register physical;omega,legal.2.1⟩,rfl,rfl,rfl⟩

theorem cooling (a:Saved B.env file.env c) (blk:atReg B.env .blk 0) (cfg:Const B.env)
    (same:Decode.Pad B.main file.main) (aux:file.aux=B.aux)
    (loc:Site prog b n cool):
    ∃Y,Run codec I prog (atPC σ file n) (.step (atPC σ Y (n+3))) 9 ∧ Intact B Y ∧ Y.main=file.main:=by
  let x:=save file .old (B.env .old).val
  let y:=save x .hit (B.env .hit).val
  let z:=save y .blk 0
  have first:=compute (C:=codec) (I:=I) (σ:=σ) (H:=file) (dst:=.old)
    (loc.cap.down (show n≤n+3 by omega)) (loc.line 0 (by decide)) (var_read a.prior) (B.env .old).property
  have s:atReg x.env .outer (B.env .hit).val:=a.saved
  have sc:=compute (C:=codec) (I:=I) (σ:=σ) (H:=x) (dst:=.hit)
    (loc.cap.down (show n+1≤n+3 by omega)) (loc.line 1 (by decide)) (var_read s) (B.env .hit).property
  have end₀:=compute (C:=codec) (I:=I) (σ:=σ) (H:=y) (dst:=.blk)
    (loc.cap.down (show n+2≤n+3 by omega)) (loc.line 2 (by decide)) Eval.zero fits_zero
  refine ⟨z,.more first (.more sc (.one end₀)),⟨same,aux,?_⟩,rfl⟩
  have eq : ∀r:Reg,r=.blocks∨r=.width∨r=.dig→(file.env r).val=(B.env r).val:=
     fun r h=>congrArg Subtype.val (a.carry r h)
  intro r i j t l m v
  have e₀:(z.env .blk).val=0:=ownEnv y .blk fits_zero
  have e₁:(file.env .labels).val=1:=a.one
  have e₂:(file.env .scale).val=(-1):=a.neg
  cases r <;> first | contradiction | exact ownEnv file .old (B.env .old).property |
    exact ownEnv x .hit (B.env .hit).property | exact e₀.trans (Eq.symm blk) |
    exact e₁.trans (Eq.symm cfg.one) | exact e₂.trans (Eq.symm cfg.neg) |
    exact eq .blocks (by simp) | exact eq .width (by simp) | exact eq .dig (by simp)
#print axioms warming
#print axioms cooling

end Flag
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
