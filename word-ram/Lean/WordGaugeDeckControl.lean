import WordGaugeDeckCtrl
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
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

open Reopen Reopen.Gauge Reopen.Gauge.Heritage
open WordRAM.FieldCPU.DonorScan.Deck (read Site Pad Stable)
open WordBootGate (save)
open WordBootAuxCPU (atPC)
open WordRAM.Native.Low32.Chrono.Tint.Archive (Stationary apexE)

open WordRAM.FieldCPU.DonorScan.Deck.Issue (cmds len putIx Provides perform frame)
open WordRAM.FieldCPU.DonorScan.Deck (Ink compute)
open WordBootCursor (write write_read write_other)
variable {d₀ M:Nat} {τ:Ordinary.State b f₀}

open Reopen.Gauge.Device
open WordRAM.FieldCPU.DonorScan (RawReady Labels)
variable {g₁:Tray F} {ks:List Nat} {X:Ctrl F P}

open WordRAM.FieldCPU (Start state)
open ParityRectRun (jump)
open WordRAM.FieldCPU.DonorScan (archiveFront stateIndex activeQuery liveOpposite)
open WordRAM.Native.Low32.Chrono.Tint.Archive (Chain more reached)
open StencilPort (header)
open StencilStartup (directory)
open PortClip (Live Returned)
open PortChart (tape)
open RollKernel (Recipe)
variable {S:FiveStore.Store F} {Y:Ctrl F P} {l halt:Nat}

def loaderFee (c:Cursor sc u) (M j:Nat):=98+charge (physical u.n) M (totalT c+j)
theorem loadCtrl (a:Recipe .rect (2*l) (4*l+1)) (front back:List Code)
    (s:Boot file.env c p M)
    (stock:Supply file.main c) (off:atReg file.env .ti (j+1:Nat))
    (cur:Chain file.main (physical u.n) c xs (j+1))
    (legal:u.Legal) (re:Reach a.tab sc u (contactAt c).x)
    (fresh:fromCut c j∈(contactAt c).x.harvest.board.new)
    (live:Live a.tab u S X) (deck:Stowed a.tab X c p M)
    (pre:Start (image a front back halt) u (jump X front.length) n)
    (high:front.length+79≤n) (fit:Small b n):
    let pc:=(archiveFront (prelude front halt) front.length).length
    ∃y Y t,Run codec I (image a front back halt) (state codec file (jump X front.length))
      (.step (state codec Y (jump y pc))) t ∧
      t≤loaderFee c M j ∧ Start (image a front back halt) u (jump y pc) (n+t) ∧
      Y.main=file.main ∧ Y.aux=file.aux ∧ Boot Y.env c p M ∧ atReg Y.env .ti j ∧
      Live a.tab u S y ∧ Stowed a.tab y c p M ∧
      RawReady u (activeQuery c j) y (liveOpposite c xs j) ∧
      Labels y (compact c) (fun _=>0) (y.index 30) (liveOpposite c xs j) ∧
      y.index 25=totalT c+j ∧ (activeQuery c j).pivot<physical u.n ∧
      (∀i∈(more c xs).tray.axes,i<physical u.n) ∧
      (∀i∈liveOpposite c xs j,compact c i<totalT c) ∧
      (∀i∈liveOpposite c xs j,fromAxis c (compact c i)=i) ∧
      (∀i,i<24∨36<i→i<M∨M+physical u.n≤i→y.index i=X.index i) ∧
      y.field=X.field ∧ y.result=X.result ∧ y.value=X.value:=by
  intro pc
  obtain ⟨τ,Y,t,r,sv,ch,my,ay,by₀,jy,fee⟩:=newLoad (codec:=codec) (σ:=lower b codec X)
    (I:=I) (halt:=halt) a front back (fit.down (by omega)) s stock off cur legal re fresh
  obtain ⟨rr,pre'⟩:=reloadRun pre (by rw [longLength];exact high) r ch
  obtain ⟨live',deck'⟩:=reloadHeld deck s pre fit ch live
  have ix:Agrees (reload X τ) τ M (physical u.n):=by
    intro i hi;exact reload_eq _ _ (s.fit.down (by have:=s.low;omega))
  have v:=reached cur.orderNow
  have cells:=deck'.tapeAt ((ix _ (.inl (by decide))).trans sv.bank)
  obtain ⟨bank,lab,id⟩:=sv.resolve s v ix cells
  have row:=stock.panel cur
  have t₀:Panel Y.main c j:=by rw [my];exact row
  have tip:=(t₀.raw by₀.toConst jy legal re by₀.terms.small).2
  refine ⟨_,_,_,rr,fee,pre',my,ay,by₀,jy,live',deck',bank,lab,id,tip,?_,?_,?_,
    fun i hi m=>reloadSame s pre fit ch hi m,rfl,rfl,rfl⟩
  · exact fun i mi=>(aliasing v legal re mi).1
  · exact fun i mi=>(aliasing v legal re (oppositeAxis mi)).2.1
  exact fun i mi=>(aliasing v legal re (oppositeAxis mi)).2.2

theorem retainedCtrl (a:Recipe .rect (2*l) (4*l+1)) (front back:List Code)
    (s:Boot file.env c p M)
    (stock:Supply file.main c) (off:atReg file.env .ti (j+1:Nat))
    (cur:Chain file.main (physical u.n) c xs (j+1))
    (legal:u.Legal) (re:Reach a.tab sc u (contactAt c).x)
    (notNew:fromCut c j∉(contactAt c).x.harvest.board.new)
    (pre:Start (image a front back halt) u (jump X front.length) n)
    (high:front.length+79≤n) (fit:Small b n):
    let z:=stepFile file c j
    let d:=(prelude front halt).length
    Run codec I (image a front back halt) (state codec file (jump X front.length))
      (.step (state codec z (jump X d))) 97 ∧
      Boot z.env c p M ∧ atReg z.env .ti j ∧
      Start (image a front back halt) u (jump X d) n:=by
  obtain ⟨r,bo,o⟩:=oldLoad (codec:=codec) (σ:=lower b codec X) (I:=I) (halt:=halt)
    a front back (fit.down (by omega)) s stock off cur legal re notNew
  exact ⟨r,bo,o,⟨⟨by change (prelude front halt).length≤n;rw [shortLength];omega,
    pre.moves.2⟩,pre.prog,pre.rows,pre.pairs,pre.columns⟩⟩

#print axioms loadCtrl
#print axioms retainedCtrl
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
