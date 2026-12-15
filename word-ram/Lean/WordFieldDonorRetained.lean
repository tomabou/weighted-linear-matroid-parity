import WordGaugeDeckControl
import WordFieldDonorSweepFold
import WordFieldDonorArchiveVisit

/-! The old-cut route of the fixed contact sweep is a concrete branch:
it decrements the actual loop register, records a zero donor, and jumps
back to the same loop head without touching the field matrix. -/
namespace WordRAM.FieldCPU.DonorScan
open Lean.Grind WordRAM Ordinary Native ParityCode ParityRectRun
open PortChart.Exit.RoundState.Rotor (Cursor)
open PortClip (Live)
open RollKernel (Recipe)
open PortBill (physical)
open WordRelative.Source (contactAt Reach)
open WordRAM.Native.Low32.Chrono.Tint
open WordRAM.Native.Low32.Chrono.Tint.Archive (Chain)
open WordRAM.Native.Low32.Flat (fromCut)
open WordBootAuxCPU (atPC)
open WordBootGate (save)

set_option maxRecDepth 8900
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {c : Cursor sc u} {b f j n l M p m halt : Nat}
  {x : Ctrl F P} {S : FiveStore.Store F} {r : Nat→Nat} {xs : List Nat}

theorem retainedHead (a : Recipe .rect (2*l) (4*l+1)) (C : Codec F f) (H : File b)
    (weights : Ix b→Word b) (front back : List Code)
    (pre : Start (Alumni.image a front back halt) u (jump x front.length) n)
    (high : front.length+79≤n) (fit : Small b n)
    (boot : Alumni.Boot H.env c p M) (stock : Alumni.Supply H.main c)
    (atCut : atReg H.env .ti (j+1:Nat)) (current : Chain H.main (physical u.n) c xs (j+1))
    (legal : u.Legal) (re : Reach a.tab sc u (contactAt c).x)
    (notNew : fromCut c j∉(contactAt c).x.harvest.board.new)
    (rank : WordRAM.GaugeRelocated.Ranks H.main m r) :
    ∃Y q,Run C ⟨image b C u,weights⟩ (Alumni.image a front back halt)
      (state C H (jump x front.length)) (.step (state C Y (jump x front.length))) q ∧
      q≤104+600*physical u.n ∧
      Alumni.Boot Y.env c p M ∧ Alumni.Supply Y.main c ∧ atReg Y.env .ti j ∧
      Chain Y.main (physical u.n) c (xs++[fromCut c j]) j ∧
      WordRAM.GaugeRelocated.Ranks Y.main m r ∧ KeepArchive H Y := by
  let pr:=Alumni.image a front back halt
  let Z:=Alumni.stepFile H c j
  let I : InputROM b f := ⟨image b C u,weights⟩
  let d:=(Alumni.prelude front halt).length
  have shape : d=front.length+75 := Alumni.shortLength ..
  have cap : Small b (d+1) := fit.down (by omega)
  have cap2 : Small b (d+2) := fit.down (by omega)
  obtain ⟨load,known,ti,_⟩:=Alumni.retainedCtrl (codec:=C) (I:=I) (halt:=halt) a front back
    boot stock atCut current legal re notNew pre high fit
  obtain ⟨lit,exec,_⟩ := retainedAt a (Alumni.prelude front halt) front.length back
  obtain ⟨G,k,arch,fee,delta,next⟩ :=
    visitRetained (C:=C) (I:=I) (σ:=lower b C x) (H:=Z) cap lit exec current known.toConst known.terms ti notNew
  let Y : File b := {save Z .tj 0 with main:=G}
  have jmp := Alumni.oldReturn (codec:=C) (I:=I) (σ:=lower b C x) (file:=Y)
    a front back (halt:=halt) cap2
  have lo : Run C I pr (atPC (lower b C x) H front.length) (.step (atPC (lower b C x) Z d)) 97 := load
  have total : Run C I pr (atPC (lower b C x) H front.length)
      (.step (atPC (lower b C x) Y front.length)) (97+(k+1)) :=
    lo.append (arch.append (.one jmp))
  have e (r : Reg) (ne : r≠.tj) : Y.env r=Z.env r := by
    simp [Y,save,bind,ne]
  have ready := known.next (fun i _ _ _ _ p=>e i p)
  have held := KeepArchive.fromDelta (show Y.aux=H.aux from rfl) delta
  have valid : WordRAM.GaugeRelocated.Ranks Y.main m r :=
    ⟨rank.small,fun i mi=>(held.plane 22 i (boot.space.down (by decide)) (by decide) (by decide) 0).trans (rank.read i mi)⟩
  refine ⟨Y,97+(k+1),total,by omega,ready,stock.relay boot delta,?_,next,valid,held⟩
  unfold atReg at *
  rw [e .ti (by decide)];exact ti

#print axioms retainedHead
end WordRAM.FieldCPU.DonorScan
