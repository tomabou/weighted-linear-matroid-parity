import WordGaugeBitmapLift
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

theorem native (logical:Bool) (front back:List Code)
    (legal:u.Legal) (re:Reach T sc u (contactAt c).x)
    (w:Charged c B B L₀ R₀ w₀ K) (m:Hints B.main (src c)) (g:Trail c H B)
    (a:tracks H.main 0 (physical u.n) (number (contactAt c).x.line.desk))
    (ds:Pane.Directory b fuel (directory T u.n) (physical u.n) X (contactAt c).x.line name)
    (model:WordField.Indexed (contactAt c).x.line name top)
    (r:Record.Data B.main (physical u.n) (contactAt c).x)
    (buf:Buffer T S (physical u.n) t (directory T u.n) X)
    (here:X.ix 16=grand u) (extent:limit T u≤X.ix (header T+1))
    (pre:Start (afterMark T front logical++back) u (pack ctrl X front.length) n)
    (le:fuel≤n) (high:front.length+104≤n) (fit:Small b n):
    let L:=afterMark T front logical
    let selected:=address logical name
    ∃(A:File b) (Y:RollCode.Tape F) (j:Nat),
      Run codec I (L++back) (state codec B (pack ctrl X front.length))
        (.step (state codec A (pack ctrl Y L.length))) j ∧
      j≤charge T c ∧ Start (L++back) u (pack ctrl Y L.length) (n+j) ∧
      Buffer T S (physical u.n) t (directory T u.n) Y ∧
      Y.ix (StencilPivotCursor.key (directory T u.n) (physical u.n)+3)=nodes u ∧
      queueBase T u+2*physical u.n≤Y.ix (header T+1) ∧
      PortBitmap.Marked (physical u.n) (queueBase T u)
        ((src c).board.X.map selected) ((src c).board.Y.map selected) Y ∧
      Charged c A A L₀ R₀ w₀ K ∧ Hints A.main (src c) ∧
      Record.Data A.main (physical u.n) (contactAt c).x ∧
      Intact B A ∧ Panels A.main c name ∧
      (∀i,Outside T u i→Y.ix i=X.ix i) ∧ Y.mem=X.mem:=by
  intro L selected
  have dir:=raiseDir (s:=(contactAt c).x) ds le fit
  have cap:=fit.down (Nat.le_trans extent (pre.moves.2 (header T+1)))
  have h:Small b (header T):=cap.down (by unfold limit queueBase PortChart.flags PortChart.archive;omega)
  have dim:=stateIndex (x:=pack ctrl X front.length) codec h (fit.down (pre.moves.2 _))
  have z:=stateIndex (x:=pack ctrl X front.length) codec (w.reg.fixed.space.down (show 16≤66 by decide))
    (fit.down (pre.moves.2 _))
  obtain ⟨τ,A,j,run,cost,e,p,o,d,keep,data,res⟩:=shown (codec:=codec) (I:=I) (logical:=logical)
    (front:=front) (back:=back) legal re w m g a dir model
    (lowerDisplay (dest:=front.length) codec pre fit) buf (z.trans here) (dim.trans buf.live.dim)
    cap (fit.down high)
  obtain ⟨ev,st,bf,same,mem⟩:=reloadMarked pre fit buf extent high run keep data res
  obtain ⟨mt,rt⟩:=e.routed w m r
  have len:L.length=front.length+104:=afterLength .. 
  rw [len]
  refine ⟨_,_,_,ev,cost,st,bf,?_,?_,marked X o cap,e.full w,mt,rt,e,p,same,mem⟩
  · rw [←regEq]
    have sm:=cap.down (show register T u≤limit T u by have:=ptrLow T u;unfold limit;omega)
    exact (show (liftTape X τ).ix (register T u)=read τ (register T u) from ite_eq_left sm).trans d
  rw [same _ (Outside.headerAt _ _)]
  exact extent

#print axioms native

end Flag
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
