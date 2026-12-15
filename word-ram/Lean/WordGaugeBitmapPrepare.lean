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

def decodeCode (T:TensorBlocks.Table) (n:Nat):List Code:=
   Consult.Track.Sweep.code T n++Prescan.code (n+22)
def beginCode (T:TensorBlocks.Table) (n:Nat):List Code:=guardCode T++decodeCode T (n+6)

theorem prepare (legal:u.Legal) (re:Reach T sc u (contactAt c).x)
    (w:Charged c B B L₀ R₀ w₀ K) (m:Hints B.main (src c)) (g:Trail c H B)
    (a:tracks H.main 0 (physical u.n) (number (contactAt c).x.line.desk))
    (ds:Pane.Directory b n (directory T u.n) (physical u.n) X (contactAt c).x.line name)
    (model:WordField.Indexed (contactAt c).x.line name top)
    (d:Display codec ctrl X σ n)
    (buf:Buffer T S (physical u.n) t (directory T u.n) X)
    (here:labelAt σ (.reg 16)=grand u)
    (phys:labelAt σ (.reg (header T))=physical u.n)
    (le:directory T u.n+16*physical u.n≤n) (fit:Small b n)
    (loc:Small b (front.length+40)):
    ∃τ Y j,Run codec I (front++beginCode T front.length++back) (atPC σ B front.length)
        (.step (atPC τ Y (front.length+40))) j ∧ j≤37+230*physical u.n ∧
      Saved B.env Y.env c ∧ Panels Y.main c name ∧ Decode.Pad B.main Y.main ∧ Y.aux=B.aux ∧
      Display codec ctrl X τ n:=by
  let n₀:=front.length+6
  let seg:=decodeCode T n₀
  let q:=front++beginCode T front.length++back
  obtain ⟨A,e,d1,j,j'⟩:=guardPrice (codec:=codec) (I:=I) front (seg++back)
      (loc.down (by omega)) w here phys
  rw [←List.append_assoc,List.append_assoc front] at e
  have first:Run codec I q (atPC σ B front.length) (.step (atPC σ A n₀)) 30:=e
  have l:Site q b front.length (beginCode T front.length):=
     ⟨loc,fun i hi=>WordBootCell.embedded front (beginCode T front.length) back _ hi⟩
  have z:Site q b n₀ (decodeCode T n₀):=l.right
  have x:Site q b n₀ (Consult.Track.Sweep.code T n₀):=z.left
  have y:Site q b (n₀+22) (Prescan.code (n₀+22)):=z.right
  have hd:Small b (header T+5):=fit.down (by unfold directory at le;omega)
  have pos:Probe.Lines b n₀ (Consult.Track.Sweep.code T n₀) q:=⟨x.cap,x.line⟩
  obtain ⟨h,run,v,st⟩:=Consult.Track.Sweep.ready (I:=I) (H:=A) pos (d1.space.down (by decide)) le fit hd buf d
  have live:tracks A.main 0 (physical u.n) (number (contactAt c).x.line.desk):=by
    intro i hi;rw [j,g.live];exact a _ hi
  obtain ⟨τ,Y,k,act,cost,pr,g'⟩:=Prescan.scan (I:=I) (pc:=n₀+22)
    ⟨y.cap,y.line⟩ ds v model st live d1.toConst
  have pm:=pr.same
  rw [j] at pm
  exact ⟨_,_,_,first.append (run.append act),by omega,
     d1.keep (fun r u v x _=>pr.fresh _ u v x),installPanels legal re w m g pr j,pm,pr.aux.trans j',g'⟩

#print axioms prepare

end Flag
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
