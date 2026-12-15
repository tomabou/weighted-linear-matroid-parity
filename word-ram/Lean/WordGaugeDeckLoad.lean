import WordGaugeDeckReady
import WordGaugeDeckStow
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

open WordRAM.FieldCPU (state)
open ParityRectRun (jump)
open WordRAM.FieldCPU.DonorScan (archiveFront stateIndex activeQuery liveOpposite)
open WordRAM.Native.Low32.Chrono.Tint.Archive (Chain more reached)
open StencilPort (header)
open StencilStartup (directory)
open PortClip (Live Returned)
open PortChart (tape)
open RollKernel (Recipe)
variable {S:FiveStore.Store F} {Y:Ctrl F P} {l halt:Nat}

open WordRAM.Native.Low32.Chrono.Tint.Archive (InputMap startAt Unchanged)
open WordBootWeightInit (litAt)
open WordBootGate (ownEnv captureAt)
open WordRAM.FieldCPU.Gift (Charged)

open WordRAM.FieldCPU.DonorScan.Deck (Filled)

def launchDeck (T:TensorBlocks.Table) (front:List Code):=front++readyCode T front.length
theorem launchLength (T:TensorBlocks.Table) (front:List Code):
    (launchDeck T front).length=front.length+84:=by rw [launchDeck,List.length_append,readyLength]

theorem launchSite (a:Recipe .rect (2*l) (4*l+1)) (front back:List Code)
    (cap:Small b (front.length+84)):
    Site (image a (launchDeck a.tab front) back halt) b front.length (readyCode a.tab front.length):=by
  obtain ⟨rest,h⟩:=WordRAM.FieldCPU.DonorScan.beforeBody a
    (prelude (launchDeck a.tab front) halt) (launchDeck a.tab front).length back
  refine ⟨by rw [readyLength];exact cap,?_⟩
  intro i mi
  rw [image,h,prelude,launchDeck,List.append_assoc,List.append_assoc,List.append_assoc,
    List.getD,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_append_left mi]
  rfl

theorem readyCtrl (a:Recipe .rect (2*l) (4*l+1)) (front back:List Code)
    (s:Sources file.main c) (plane:atReg file.env .seen 22) (neg:atReg file.env .scale (-1))
    (g:X.index 16=grand u) (phys:X.index (header a.tab)=physical u.n)
    (legal:u.Legal) (re:Reach a.tab sc u (contactAt c).x) (next:Reach a.tab sc u (after c))
    (live:Live a.tab u S X)
    (bound:block a.tab u+physical u.n≤X.index (header a.tab+1))
    (pre:WordRAM.FieldCPU.Start (image a (launchDeck a.tab front) back halt) u (jump X front.length) n)
    (high:front.length+84≤n) (fit:Small b n) (sp:Small b (peak a.tab u))
    {rr:Nat→Nat} (ranks:GaugeRelocated.Ranks file.main m rr):
    let p:=room a.tab u
    let M:=block a.tab u
    let start:=launchDeck a.tab front
    ∃y Y t,Run codec I (image a start back halt) (state codec file (jump X front.length))
      (.step (state codec Y (jump y start.length))) t ∧
      t≤readyFee a.tab c ∧ WordRAM.FieldCPU.Start (image a start back halt) u (jump y start.length) (n+t) ∧
      Clear file.main Y.main ∧ Y.aux=file.aux ∧ Boot Y.env c p M ∧ atReg Y.env .ti (totalC c) ∧
      Live a.tab u S y ∧ Stowed a.tab y c p M ∧ Supply Y.main c ∧ Chain Y.main (physical u.n) c [] (totalC c) ∧
      GaugeRelocated.Ranks Y.main m rr ∧
      (∀i,i<24∨36<i→i<p∨p+physical u.n≤i→y.index i=X.index i) ∧
      y.field=X.field ∧ y.result=X.result ∧ y.value=X.value:=by
  intro p M start
  have sm:Small b 66:=sp.down (by unfold peak;omega)
  have h:=stateIndex (x:=X) codec (sp.down (show header a.tab≤peak a.tab u by
    unfold peak block directory;omega)) (fit.down (pre.moves.2 _))
  have l:=stateIndex (x:=X) codec (sm.down (show 16≤66 by decide)) (fit.down (pre.moves.2 _))
  obtain ⟨τ,Y,t,r,cost,frame,aux,boot,pos,supply,chain,cells,ch⟩:=readyRun (codec:=codec) (I:=I)
    (σ:=lower b codec X) (launchSite a front back (halt:=halt) (fit.down high)) s plane neg
    (l.trans g) (h.trans phys) legal re next sp
  have ch':Changes (lower b codec X) τ p (physical u.n):=
    ⟨fun i si a b=>ch.1 _ si a (by have:=four legal next;unfold p at *;omega),ch.2⟩
  obtain ⟨run,pre'⟩:=reloadRun pre high r ch'
  obtain ⟨live',deck⟩:=stow boot pre fit ch' live cells bound
  have eq:start.length=front.length+84:=launchLength _ _
  rw [eq]
  exact ⟨_,_,_,run,cost,pre',frame,aux,boot,pos,live',deck,supply,chain,
    ⟨ranks.small,fun i mi=>(frame.stays.read 22 (sm.down (by decide)) (by decide) (by decide)
      (by decide) _ _).trans (ranks.read i mi)⟩,
    fun i h w=>by
      by_cases si:Small b i
      · rw [reload_eq _ _ si,ch'.1 _ si h w]
        exact stateIndex codec si (fit.down (pre.moves.2 i))
      exact ite_eq_right si,rfl,rfl,rfl⟩
#print axioms readyCtrl
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
