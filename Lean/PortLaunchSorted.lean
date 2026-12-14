import PortLaunchBitmap
import PortLaunchTrackedAttach
import PortBitmapDesk
import BoardTrack

/-! The slot-tracked startup can supply actual compacted row and
column arrays. No physical permutation or side map is assumed. The
proof records *only* what survives bitmap compaction: e.g. decoder
scratch registers 10–17 are deliberately not claimed to survive. -/
namespace PortLaunch
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart PortPivot
open TensorBlocks (Table)
open StencilPort (header)
open StencilStartup (directory)
open StencilPivotCursor (key)
open ParityPriceDigits (count)
open PortBitmap (order)

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {t : Table} {D : Job F P} {x y z : Ctrl F P} {price : Cmd}

def orderedR (D : Job F P) := order D.N (phase2 D.u D.d).B
def orderedC (D : Job F P) := order D.N (phase2 D.u D.d).N

theorem Window.top (a : Window (queueBase t D.u) D.N x y) :
    y.index (header t+1) = x.index (header t+1) := by
  have := StencilQuiet.low t
  have := (room t D).2.1
  exact a.keep _ (by omega) (by omega)

theorem Window.tracks (a : Window (queueBase t D.u) D.N x y)
    (h : Tracks t D.u (initialLabels D.u (phase2 D.u D.d).B) x) :
    Tracks t D.u (initialLabels D.u (phase2 D.u D.d).B) y := by
  have := archiveMin t D.positive
  refine h.move (fun i hi => a.keep _ ?_ ?_) (fun i hi => a.keep _ ?_ ?_)
  · unfold flags; omega
  · unfold queueBase; omega
  · unfold positions queueBase flags; omega
  · unfold positions Job.N; omega

variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

structure Sorted (t : Table) (D : Job F P) (z : Ctrl F P) : Prop where
  fresh : Fresh t D z
  archive : PortRelease.Archive t D.u D.d (phase2 D.u D.d).B z
  queue : queueBase t D.u + 2*D.N ≤ z.index (header t+1)
  empty : z.result=[]
  input : PortPeelABI.Input t D.N (directory t D.u.n) (queueBase t D.u)
    (orderedR D) (orderedC D) (tape z)
  time : origin z = -stamp D

theorem Decoded.compact (h : Decoded t D x)
    (m : PortRelease.Archive t D.u D.d (phase2 D.u D.d).B x)
    (space : queueBase t D.u+2*D.N ≤ x.index (header t+1)) (empty : x.result=[])
    (pc : Nat) :
    ∃ y v, Runs D.sc D.u (paint t) x y (1728*D.u.n) ∧
      StencilCode.Runs (PortBitmapCompact.cmd t) (tape y) v (PortBitmapCompact.fee D.N) ∧
      Window (queueBase t D.u) D.N x (RollCode.pack y v pc) ∧
      Sorted t D (RollCode.pack y v pc) := by
  obtain ⟨y,r,w⟩ := paintRun h space
  have s := (PortWeighted.started (price:=skip) (D:=D) (t:=t)
    (y:=ParityRectRun.jump y (addr (readyBody t skip))) rfl ((Still.refl y).jump _ |>.fresh w.fresh)).buffer
  have f := (w.frame.archive m).metadata.pairs
  have ct : (tape y).ix (key (directory t D.u.n) D.N+3) = count D.u := by
    rw [archiveDir] at f
    exact f
  have le : count D.u ≤ D.N := by have := D.cap;unfold Job.N;omega
  have ptr : queueBase t D.u=key (directory t D.u.n) D.N+8+count D.u := by
    unfold queueBase flags StencilPivotCursor.key Job.N
    rw [archiveDir]
  have hi : queueBase t D.u+2*D.N ≤ (tape y).ix (header t+1) :=
    Nat.le_trans space (Nat.le_of_eq w.frame.top.symm)
  obtain ⟨v,exec,o⟩ := PortBitmapCompact.run (x:=tape y) s ct le ptr hi w.marked
  have a : Window (queueBase t D.u) D.N x (RollCode.pack y v pc) :=
    w.frame.trans ⟨o.fixed,o.mem,rfl,rfl⟩
  refine ⟨y,v,r,exec,a,a.fresh h.fresh space,a.archive m,
    Nat.le_trans space (Nat.le_of_eq a.top.symm),a.result.trans empty,o.input,?_⟩
  unfold origin
  rw [a.value]
  exact h.time

#print axioms Window.top
#print axioms Window.tracks
#print axioms Decoded.compact

end PortLaunch
