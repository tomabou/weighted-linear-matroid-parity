import PortRosterSorted
import PortLaunchSorted
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The compacted phase-two arrays seed the persistent physical roster
without re-reading the input, buying a comparison oracle, or changing
any payload in the two temporary banks. -/
namespace PortRoster
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud PortPivot
open PortEvent hiding flags
open ParityPriceDigits (count)
open TensorBlocks (Table)
open StencilPort (header)
open StencilStartup (directory)
open StencilRelink (Buffer)
open PortChart.Replay (Untouched jumped hop hopRun)
set_option maxHeartbeats 480000
set_option maxRecDepth 5000

variable {F P : Type} {u : Input F P} {x y z : Ctrl F P} {t : Table}
variable {R C : List Nat} {N i j : Nat}

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P}

variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P}

theorem Frame.fresh (a : Frame t D.u x y) (h : Fresh t D x) (lay : Layout t D.u x) :
    Fresh t D y := by
  have := bounds t D.u
  have b := (PortWeighted.started (price:=skip)
    (y:=jump x (addr (readyBody t skip))) rfl ((PortLaunch.Still.refl x).jump _ |>.fresh h)).buffer
  have keep := a.buffer lay b
  exact ⟨h.signed.move a.val,a.res.trans h.result,keep.live,keep.directory,keep.ptr,
    (a.same _ (by omega) (by omega) (by omega)).trans h.base,
    fun i hi j hj=>(congrFun a.field _).trans (h.data i hi j hj)⟩

theorem Merge.Safe.sorted (a : Merge.Safe t D.u x y) (h : PortLaunch.Sorted t D x)
    (lay : Layout t D.u x) : PortLaunch.Sorted t D y := by
  have := bounds t D.u
  have top : y.index (header t+1)=x.index (header t+1) :=
    a.keep _ (by omega) (by omega)
  have hi := archiveMin t D.positive
  have e := (Storage.move (y:=y) ⟨h.archive.metadata,h.archive.flags⟩
    (fun i lo l => a.frame.same i (by omega) (.inl l) (.inl (by omega))))
  refine ⟨a.frame.fresh h.fresh lay,⟨e.manifest,e.status,by rw [top];exact h.archive.room⟩,
    by rw [top];exact h.queue,a.res.trans h.empty,
    a.raw (R:=(phase2 D.u D.d).B) (C:=(phase2 D.u D.d).N) h.input,?_⟩
  unfold PortLaunch.origin
  rw [a.val]
  exact h.time

theorem launchRun (ht : D.header=header t) (h : PortLaunch.Sorted t D x) :
    ∃ y, Runs D.sc D.u (Merge.cmd t) x y (8256*D.u.n) ∧ Merge.Safe t D.u x y ∧
      Layout t D.u y ∧ Encoded t D.u (initial (phase2 D.u D.d).B (phase2 D.u D.d).N) y ∧
      PortLaunch.Sorted t D y := by
  have lay := atLaunch ht h.fresh h.archive.metadata
  obtain ⟨y,p,g,k,_⟩ := Merge.run D.sc lay
    (R:=(phase2 D.u D.d).B) (C:=(phase2 D.u D.d).N) h.input
  have := D.positive
  exact ⟨y,p.mono (by unfold fee;omega),g,g.frame.layout lay,k,g.sorted h lay⟩

#print axioms Frame.fresh
#print axioms Merge.Safe.sorted
#print axioms launchRun
end PortRoster
