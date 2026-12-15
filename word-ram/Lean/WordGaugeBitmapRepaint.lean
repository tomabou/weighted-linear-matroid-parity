import WordGaugeBitmapPaint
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

theorem native (front back:List Code) (legal:u.Legal) (re:Reach T sc u (contactAt c).x)
    (w:Charged c B B L₀ R₀ w₀ K) (s:Panels B.main c name)
    (buf:Buffer T S (physical u.n) t (directory T u.n) X)
    (here:X.ix 16=grand u) (extent:limit T u≤X.ix (header T+1))
    (pre:Start (afterWrite T front++back) u (pack ctrl X front.length) n)
    (high:front.length+70≤n) (fit:Small b n):
    let L:=afterWrite T front
    ∃(A:File b) (Y:RollCode.Tape F) (j:Nat),
      Run codec I (L++back) (state codec B (pack ctrl X front.length))
        (.step (state codec A (pack ctrl Y L.length))) j ∧
      j≤charge T c ∧ Start (L++back) u (pack ctrl Y L.length) (n+j) ∧
      Buffer T S (physical u.n) t (directory T u.n) Y ∧
      Y.ix (StencilPivotCursor.key (directory T u.n) (physical u.n)+3)=nodes u ∧
      queueBase T u+2*physical u.n≤Y.ix (header T+1) ∧
      PortBitmap.Marked (physical u.n) (queueBase T u)
        ((src c).board.X++(src c).board.C) ((src c).board.Y++(src c).board.T) Y ∧
      Charged c A A L₀ R₀ w₀ K ∧ A.main=B.main ∧ A.aux=B.aux ∧
      (∀i,(i<27∨36<i)→i≠register T u→(i<queueBase T u∨limit T u≤i)→Y.ix i=X.ix i) ∧
      Y.mem=X.mem ∧ Y.ix 16=grand u:=by
  intro L
  have cap:=fit.down (Nat.le_trans extent (pre.moves.2 (header T+1)))
  have h:Small b (header T):=cap.down (by unfold limit queueBase PortChart.flags PortChart.archive;omega)
  have dim:=stateIndex (x:=pack ctrl X front.length) codec h (fit.down (pre.moves.2 _))
  have z:=stateIndex (x:=pack ctrl X front.length) codec (w.reg.fixed.space.down (show 16≤66 by decide))
    (fit.down (pre.moves.2 _))
  obtain ⟨τ,A,j,run,cost,p,e,d⟩:=painted (codec:=codec) (I:=I) (σ:=lower b codec (pack ctrl X front.length))
    front back legal re w s (z.trans here) (dim.trans buf.live.dim) cap (fit.down high)
  have memAt (i:Nat) (si:Small b i) (low:i<27∨36<i) (neq:i≠register T u) (off:i<queueBase T u∨limit T u≤i):
      read τ i=X.ix i:=(p.keep _ si low neq off).trans (stateIndex codec si (fit.down (pre.moves.2 i)))
  obtain ⟨ev,st,bf,same,mem⟩:=reloadMarked pre fit buf extent high run
    (fun i si a=>memAt _ si (by have:=a.1;omega) a.2.1 a.2.2) p.data p.out
  have saved (i:Nat) (low:i<27∨36<i) (neq:i≠register T u) (off:i<queueBase T u∨limit T u≤i):
      (liftTape X τ).ix i=X.ix i:=by
    by_cases si:Small b i
    · have r:(liftTape X τ).ix i=read τ i:=ite_eq_left si
      exact r.trans (memAt i si low neq off)
    exact ite_eq_right si
  have len:L.length=front.length+70:=afterLen ..
  rw [len]
  refine ⟨_,_,_,ev,cost,st,bf,?_,?_,marked X p.mark cap,e.full w,d,e.aux,saved,mem,?_⟩
  · rw [←regEq]
    have sm:=cap.down (show register T u≤limit T u by have:=ptrLow T u;unfold limit;omega)
    exact (show (liftTape X τ).ix (register T u)=read τ (register T u) from ite_eq_left sm).trans p.count
  · rw [same _ (Outside.headerAt _ _)]
    exact extent
  have lo:16<register T u:=by unfold register physical;have:=legal.1;have:=legal.2.1;omega
  exact (saved 16 (by decide) (by omega) (.inl (by have:=ptrLow T u;omega))).trans here

def lead (T:TensorBlocks.Table):=52*header T+10000000
theorem invoice (legal:u.Legal) (re:Reach T sc u (after c)):
    charge T c≤lead T*(u.n*u.n):=by
  have y:=sizeRoom T legal
  have n:1≤u.n:=by have:=legal.2.1;have:=legal.1;omega
  have s:u.n≤u.n*u.n:=by simpa using Nat.mul_le_mul_left u.n n
  have q:header T≤header T*(u.n*u.n):=by
    simpa using Nat.mul_le_mul_left (header T) (Nat.le_trans n s)
  have h:=Nat.mul_le_mul_right (physical u.n) (four legal re)
  unfold charge activeFee emitFee tariff lead
  unfold directory physical at y
  unfold physical at h ⊢
  simp only [Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm (totalT c) 64,Nat.mul_left_comm u.n 64] at h ⊢
  omega


#print axioms native
#print axioms invoice
end Fresh

end Flag
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
