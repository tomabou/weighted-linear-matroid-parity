import WordFieldDonorFullSweep
import PortChartGaugeReentry

/-! One complete contact archive sweep on the native Word-RAM. Its
result is the historic contact tray and all recorded route data. No
arbitrary local-transition proof appears in this interface. The input
rack and tables are supplied by the materialization stage. -/
namespace WordRAM.FieldCPU.DonorScan
open Lean.Grind WordRAM Ordinary Native ParityCode ParityRectRun
open PortChart.Exit.RoundState.Rotor (Cursor)
open PortChart.Exit.Reopen.Gauge.Device (required)
open PortChart.Exit.Reopen.Gauge.Heritage (post)
open PortClip (Live)
open RollKernel (Recipe)
open FiveBound (width)
open PortBill (physical)
open StencilClipSpec (agrees)
open WordRelative.Source (contactAt after Reach)
open WordRAM.Native.Low32.Chrono.Tint
open WordRAM.Native.Low32.Chrono.Tint.Archive (Chain more count size)
open WordRAM.Native.Low32.Flat (fromCut fromAxis axes)

set_option maxRecDepth 9500
set_option maxHeartbeats 290000
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {c : Cursor sc u} {b f l M p m halt : Nat}
  {C : Codec F f} {r : Nat→Nat} {S : FiveStore.Store F} {H : File b} {x : Ctrl F P}

theorem completedSweep (a : Recipe .rect (2*l) (4*l+1)) (C : Codec F f)
    (weights : Ix b→Word b) (head back : List Code) (n coefficient exponent R : Nat)
    (bounds : DriveBounds a head halt n) (large : Small b (visited a c M n 0))
    (good : u.Legal) (reachable : Reach a.tab sc u (contactAt c).x) (coef : required a≤coefficient)
    (rankSize : m=size c+count c)
    (price : ∀ i k,k<(after c).book.cs.length→(after c).book.sets k i=true→
      (r i=r ((axes (after c)).length+k) ↔ (activeQuery c k).target=(activeQuery c k).score (fromAxis c i)))
    (chain : Chain H.main (physical u.n) c [] (count c))
    (init : LoopData a C c weights head back halt p M n m r [] (count c) S (state C H (jump x head.length)))
    (positive : 0<u.n) (width0 : FiveStore.width S≤width u.n)
    (cuts : count c≤physical u.n)
    (rect : StencilRepeat.fee a (physical u.n)≤R*(u.n*u.n)) :
    ∃ y Y S' t,Run C ⟨image b C u,weights⟩ (Alumni.image a head back halt)
        (state C H (jump x head.length)) (.step (state C Y (jump y halt))) t ∧
      t≤6+count c*(Alumni.loaderFee c M (count c)+1)+
        PortAdaptive.factor coefficient exponent u.n*((532480+129*R)*(u.n*u.n*width u.n))+
        (19+617*physical u.n)*physical u.n ∧
      Live a.tab u S' y ∧ Alumni.Stowed a.tab y c p M ∧
      agrees (post (contactAt c).x.harvest (contactAt c).x.routes).M (FiveStore.eval S')
        (post (contactAt c).x.harvest (contactAt c).x.routes).rows
        (post (contactAt c).x.harvest (contactAt c).x.routes).cols ∧
      WordRAM.Native.Low32.Chrono.Record.Data Y.main (physical u.n) (after c) ∧ atReg Y.env .ti 0 ∧ KeepArchive H Y := by
  have v := actualVisits (halt:=halt) (p:=p) (m:=m) a C weights head back n coefficient exponent
    bounds large good reachable coef rankSize price
  obtain ⟨ys,T,Z,t,run,arch,done,keep,fee⟩:=v.billed chain init positive width0 cuts rect
  obtain ⟨y,eq,live,deck,model,cursor⟩:=done
  rw [moreComplete arch] at model
  have eq' : Z=state C Z.file (jump y halt) := eq
  rw [eq'] at run
  exact ⟨y,Z.file,T,t,run,fee,live,deck,model,arch.finish,cursor,keep⟩

#print axioms completedSweep
end WordRAM.FieldCPU.DonorScan
