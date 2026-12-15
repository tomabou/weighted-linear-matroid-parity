import WordGaugeBitmapPrepare
import WordGaugeBitmapPrint
import WordFieldRange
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

def afterMark (T:TensorBlocks.Table) (front:List Code) (logical:Bool):List Code:=
  front++beginCode T front.length++second T (front.length+40) logical

theorem afterLength (T:TensorBlocks.Table) (front:List Code) (logical:Bool):
    (afterMark T front logical).length=front.length+104:=by
  rw [afterMark,List.length_append,secondLength,List.length_append];rfl

def charge (T:TensorBlocks.Table) (c:Cursor sc u):=
    50+230*physical u.n+activeFee T u+emitFee c

def Outside (T:TensorBlocks.Table) (u:Input F P) (i:Nat):=
    (i<7∨i=9∨36<i) ∧ i≠register T u ∧ (i<queueBase T u∨limit T u≤i)

theorem shown (legal:u.Legal) (re:Reach T sc u (contactAt c).x)
    (w:Charged c B B L₀ R₀ w₀ K) (m:Hints B.main (src c)) (g:Trail c H B)
    (a:tracks H.main 0 (physical u.n) (number (contactAt c).x.line.desk))
    (ds:Pane.Directory b n (directory T u.n) (physical u.n) X (contactAt c).x.line name)
    (model:WordField.Indexed (contactAt c).x.line name top)
    (d:Display codec ctrl X σ n)
    (buf:Buffer T S (physical u.n) t (directory T u.n) X)
    (here:labelAt σ (.reg 16)=grand u)
    (phys:labelAt σ (.reg (header T))=physical u.n)
    (cap:Small b (limit T u)) (loc:Small b (front.length+104)):
    ∃τ Y j,Run codec I (afterMark T front logical++back) (atPC σ B front.length)
        (.step (atPC τ Y (front.length+104))) j ∧ j≤charge T c ∧
      Intact B Y ∧ Panels Y.main c name ∧ Printed τ c (address logical name) (queueBase T u) ∧
      read τ (register T u)=nodes u ∧ (∀i,Small b i→Outside T u i→ read τ i=X.ix i) ∧
      τ.data=σ.data ∧ τ.out=σ.out:=by
  let pre:=front++beginCode T front.length
  let tail:=second T (front.length+40) logical
  obtain ⟨g,A,l,one,k,v,s,fr,h,view⟩:=prepare (I:=I) (front:=front) (back:=tail++back) legal re
      w m g a ds model d buf here phys ds.hi ds.cap (loc.down (by omega))
  rw [←List.append_assoc] at one
  have site:Site (afterMark T front logical++back) b (front.length+40) tail:=by
    refine ⟨by rw [show tail.length=64 from secondLength ..];exact loc,fun i hi=>?_⟩
    have size:pre.length=front.length+40:=by unfold pre;rw [List.length_append];rfl
    rw [←size];exact WordBootCell.embedded pre tail back i hi
  obtain ⟨τ,Y,t,two,cost,o,f,p⟩:=printFlags (codec:=codec) (I:=I) (σ:=g) legal w v s fr h cap site
  refine ⟨_,_,_,one.append two,by unfold charge;omega,f,p,o.mark,o.count,?_,o.data.trans
    (view.data.trans d.data.symm),o.out.trans (view.out.trans d.out.symm)⟩
  rintro i si ⟨low,ne,off⟩
  exact (o.keep _ si (by omega) ne off).trans (view.fixed _ si (by unfold StencilQuiet.Fixed;omega))

#print axioms shown

end Flag
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
