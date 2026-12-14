import PortScanSetup
import PortOwnership

/-! The actual protected host starts with the blank bill. The post-scan
view is a retyping only after the physical scan has been paid for. In
either view the stored matrix and concrete records are unchanged. -/
namespace PortScanRecovered
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical lines)
open PortFreshBank (top base cap Space before Loaded Meter Session)
open StencilPort (header)
open StencilStartup (directory)
open StencilRelink (Buffer)
open TensorBlocks (Table)
open FiveBound (width)
open PortPivot (phase2 Bid)
open PortRoster (Roster Layout Encoded)
open PortPrefix (Book)
open PortWalkPath (Prepared)
open PortRawPath (Resident)
open PortLedger (Record)
open BoardCalendar (Log)
open PortFreshPairs (queue)
open RollKernel (Recipe)

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable {F P : Type} {u : Input F P} {t : Table} {x y z : Ctrl F P}
    {i j p n w N R : Nat} {s : FiveStore.Store F} {d : Bid} {L : Labels}
    {v : Book F P} {e : Record} {q : Log F P} {r : Roster} {xs B C : List Nat}

open PortScanArena (Kept Frame Arena Guard order below)
open PortLaunch (desk initialLog frontline)
open PortLaunch.Records (Item ptr)

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {k : Nat} {a : Recipe .rect (2*k) (4*k+1)} {price : Cmd}

def pool (x : Ctrl F P) (t : Table) (D : Job F P) :=
  queue D.N (lines D.u.m D.u.n) (desk D.u D.sc t x).shelf.axes

abbrev start (D : Job F P) := FiveStore.initial (phase2 D.u D.d).M
abbrev roster (D : Job F P) := PortRoster.initial (phase2 D.u D.d).B (phase2 D.u D.d).N
abbrev labels (D : Job F P) := initialLabels D.u (phase2 D.u D.d).B

structure View (h : PortRosterBootPC.Ready t price D x) (y : Ctrl F P) : Prop where
  first : Prepared t D.u D.d (labels D) (initialLog D) (start D) y (roster D)
    h.toSorted.sample.s (pool x t D) h.opened.schedule.record
  charged : Prepared t D.u D.d (labels D) h.toSorted.log (start D) y (roster D)
    h.toSorted.sample.s (pool x t D) h.opened.schedule.record
  armed : Session t D.u h.opened.schedule.record D.sc (PortPivot.normalized D.u) D.u.rows
    (ParityBud.ends (SinglePortStart.ordinary D.u ++ SinglePortStart.units D.u))
    h.toSorted.sample.s (frontline D.u D.sc t x) y (pool x t D)
  zero : PortClipVacant.Zero (FiveStore.eval (start D)) (pool x t D)
  vacant : ∀ claims, PortOwnership.Owned (start D) claims
  signed : Signed D y
  items : ∀ i ∈ (desk D.u D.sc t x).shelf.axes,
    let p := PortLaunch.Records.base t D
    100≤ptr p i ∧ ptr p i+1<p+D.N ∧
      Item y (ptr p i) ((desk D.u D.sc t x).s.g.block i) i ((desk D.u D.sc t x).s.g.h i)

theorem beforeScan (h : PortRosterBootPC.Ready t price D x)
    (f : Frame t D.u x y)
    (b : Buffer t (start D) D.N (width D.u.n) (directory t D.u.n) (tape y)) :
    View h y := by
  have g := f.kept.prepared h.opened.prepared b
  refine ⟨⟨?_,g.loaded,g.meter,g.matrix⟩,g,
    ⟨rfl,h.toSorted.armed,g.loaded,g.meter,BoardCalendar.Log.origin _,
      BoardCalendar.Log.Reversible.initial _ _⟩,PortClip.initial h.opened,
    fun _ => .initial _,h.toSorted.fresh.signed.move f.val,?_⟩
  · have m := g.resident
    exact ⟨m.banks,m.buffer,m.old,m.empty,m.layout,m.data,m.all⟩
  intro i hi
  obtain ⟨lo,room,v,w,val⟩ := h.toIndexed.read hi
  have live := order t D.u
  let p := PortLaunch.Records.base t D
  have whereAt : p=queueBase t D.u+physical D.u.n := rfl
  have dim : D.N=physical D.u.n := rfl
  have place : p≤ptr p i := by unfold ptr;omega
  change ptr p i+1<p+D.N at room
  refine ⟨lo,room,?_,?_,?_⟩
  · exact (f.keep (ptr p i) (by omega) (by omega)).trans v
  · exact (f.keep (ptr p i+1) (by omega) (by omega)).trans w
  rw [f.val]
  exact val

theorem launch (h : PortScanBoot.Ready a price D z) (wide : 128≤header a.tab) :
    ∃ (x y : Ctrl F P) (prior : PortRosterBootPC.Ready a.tab price D x),
      Runs D.sc D.u (PortScanSetup.cmd a.tab) z y (PortScanSetup.fee D.N) ∧
      PortRecordStart.Reload a.tab D x y ∧ Arena a.tab D.u (x.index 2) y ∧
      y.index 97=x.index 2 ∧ View prior y := by
  obtain ⟨x,prior,f,safe,_⟩ := h.prior
  obtain ⟨y,e,j,g,a,p,b⟩ := PortScanSetup.run h prior f safe wide
  exact ⟨x,y,prior,e,j,a,p,beforeScan prior g b⟩

#print axioms beforeScan
#print axioms launch
end PortScanRecovered

