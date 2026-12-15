import WordGaugeBitmapRecover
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

namespace Recover
variable {slot:Bool}

def fee (T:TensorBlocks.Table) (slot:Bool) (u:Input F P):=89+13*(atCell T slot u+grand u)
def patch (σ:Ordinary.State b f₀) (T:TensorBlocks.Table) (slot:Bool) (u:Input F P):=
    WordBootCursor.write (WordBootCursor.write σ 16 (atCell T slot u)) 16 (grand u)

theorem rise (loc:Site prog b n (code T slot n)) (legal:u.Legal) (even:u.m%2=0)
    (a:Const B.env) (phys:read σ (header T)=physical u.n)
    (cell:read σ (atCell T slot u)=nodes u) (sp:Small b (atCell T slot u)):
    ∃Y,Run codec I prog (atPC σ B n) (.step (atPC (patch σ T slot u) Y (n+19))) (fee T slot u) ∧
      Intact B Y ∧ Y.main=B.main ∧
      read (patch σ T slot u) 16=grand u ∧
      ∀i,Small b i→i≠16→ read (patch σ T slot u) i=read σ i:=by
  have sp16:Small b 16:=a.space.down (by decide)
  have sl:16<atCell T slot u:=by
    have h:36<header T:=by unfold header RollRowRoute.fence RollRowRoute.bank;omega
    unfold atCell stem;omega
  have ss:=sp.down (show stem T slot≤atCell T slot u by unfold atCell;omega)
  have os:Small b (offset slot):=a.space.down (by cases slot <;>decide)
  have ns:Small b (physical u.n):=by rw [←phys];exact (σ.ix _).isLt
  have cn:Small b (nodes u):=by rw [←cell];exact (σ.ix _).isLt
  have sz:=ns.down (show grand u≤physical u.n by
    have le:=legal.2.1;unfold physical grand ParityPriceDigits.count;unfold Input.n at *;omega)
  let J:=save B .terms (physical u.n)
  let L:=save J .outer (B.env .hit).val
  let U:=save L .seen (stem T slot)
  let V:=save U .inner (offset slot)
  let X:=save V .hit 0
  let Z:=save X .seen (nodes u)
  let Y:=save Z .hit (B.env .hit).val
  let τ:=WordBootCursor.write σ 16 (atCell T slot u)
  have low (i:Nat) (hi:i<19):=loc.cap.down (show n+i≤n+19 by omega)
  have line (i:Nat) (hi:i<19):=loc.line i hi
  have e0:=captureAt (C:=codec) (I:=I) (σ:=σ) (H:=B) (dst:=.terms) (a:=.reg (header T))
    (low 0 (by decide)) (line 0 (by decide))
  change labelAt σ (.reg (header T))=_ at phys
  rw [phys] at e0
  have e1:=compute (C:=codec) (I:=I) (σ:=σ) (H:=J) (dst:=.outer) (low 1 (by decide))
    (line 1 (by decide)) (var_read (show atReg J.env .hit (B.env .hit).val from rfl)) (B.env .hit).property
  have e2:=WordBootWeightInit.litAt (C:=codec) (I:=I) (σ:=σ) (H:=L) (dst:=.seen)
    (low 2 (by decide)) (line 2 (by decide)) (nat_fits ss)
  have e3:=WordBootWeightInit.litAt (C:=codec) (I:=I) (σ:=σ) (H:=U) (dst:=.inner)
    (low 3 (by decide)) (line 3 (by decide)) (nat_fits os)
  have e4:=compute (C:=codec) (I:=I) (σ:=σ) (H:=V) (dst:=.hit) (low 4 (by decide))
    (line 4 (by decide)) Eval.zero fits_zero
  have dim:atReg X.env .terms (physical u.n):=ownEnv B .terms (nat_fits ns)
  have goal₀:Eval X.main X.env addrE (atCell T slot u) 5:=
    target (ownEnv L .seen (nat_fits ss)) (ownEnv U .inner (nat_fits os)) dim sp
  have e5:=perform (C:=codec) (I:=I) (σ:=σ) (H:=X) (by simp)
    (show Site prog b (n+5) (cmds [(16,addrE)] (n+5)) from loc.right.left)
    (.cons goal₀ sp .nil) a.neg rfl
  have e11:=captureAt (C:=codec) (I:=I) (σ:=τ) (H:=X) (dst:=.seen) (a:=.ptr 16)
    (low 11 (by decide)) (line 11 (by decide))
  rw [show labelAt τ (.ptr 16)=nodes u from (readSlot sp sp16 sl).trans cell] at e11
  have cfg:Const Z.env:=⟨a.one,a.neg,a.space⟩
  have goal₁:Eval Z.main Z.env grandE (grand u) 49:=dimensions legal even cfg
    (ownEnv X .seen (nat_fits cn)) dim
  have e12:=perform (C:=codec) (I:=I) (σ:=τ) (H:=Z) (by simp)
    (show Site prog b (n+12) (cmds [(16,grandE)] (n+12)) from loc.right.right.right.left)
    (.cons goal₁ sz .nil) a.neg rfl
  have e18:=compute (C:=codec) (I:=I) (σ:=patch σ T slot u) (H:=Z) (dst:=.hit)
    (low 18 (by decide)) (line 18 (by decide))
    (var_read (show atReg Z.env .outer (B.env .hit).val from ownEnv J .outer (B.env .hit).property))
    (B.env .hit).property
  rw [show fee T slot u=3+(3+(1+(1+(3+(9+5+13*atCell T slot u+0+(3+(9+49+13*grand u+0+3)))))))
      by unfold fee;omega]
  refine ⟨Y,.more e0 (.more e1 (.more e2 (.more e3 (.more e4 (e5.append (.more e11 (e12.append
    (.one e18)))))))),⟨⟨fun _ _ _ _ _ _=>rfl,fun _ _=>rfl⟩,rfl,?_⟩,rfl,write_read _ _ sz,?_⟩
  · intro r i j k l t g
    cases r <;>first|contradiction|rfl|exact ownEnv Z .hit (B.env .hit).property
  intro i si ne
  exact (write_other _ _ sp16 si ne).trans (write_other _ _ sp16 si ne)
#print axioms rise
end Recover

end Flag
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
