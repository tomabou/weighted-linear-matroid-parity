import PortOwnerTurn
/-! The physical Touch result chooses exactly BoardCalendar.itinerary and BoardCalendar.orient. The post-condition fixes all six semantic registers. -/
namespace PortOwnerView
open Lean.Grind ParityCode ParityPrice ParityMachine
open ForestLine.Executable (Book Desk Frontline Shelf)
open PortChart.Exit (Books Network)
open PortBill (physical)
open TensorBlocks (Table)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {R N k i j l : Nat}
  {a d a₁ d₁ : Desk F P} {ms ds ms₁ ds₁ : Nat→Option Nat} {x y : Ctrl F P}
  {w v : Books P}


open PortChart hiding physical
open PortChart.Replay (hop hopRun jumped Untouched)
open PortGauge.Trim.Yard (runUp runUpRun vault)
open PortGauge.Trim.Yard.Files (rootCell)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortScanArena (Arena)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {z : Ctrl F P} {V H D C S M A B E L T n r : Nat}

namespace Arm

open BoardWalk (Legs Route Tiles)
open PeelArray (Block)
open RebuildRetire (retired)
variable {xs : Legs} {g : Nat} {b : RebuildLive.State F (Lex P)} {m : k∈b.w.keys}

theorem orientRun (sc : Scalars P) (u : Input F P) (q : Tiles)
    (a : Stated x S r g q.t (q.mate q.t) q.run)
    (lo : 49≤S) (dim : x.index 1=N) (size : q.run.length≤N)
    (ok : x.index 36≠0 ↔ ForestLine.Touch (retired b k m).M r g) :
    let z := BoardCalendar.orient b k r g (q.mate q.t) m
    ∃y D,Runs sc u orient x y (18*N+16) ∧ Moves x y S N ∧
      (D=S ∨ D=S+3*N) ∧ Stated y D r z.1 q.t z.2 (BoardCalendar.itinerary q b k g r m) := by
  let z:=setI x 39 0
  have h : Runs sc u (block [.lit 39 0]) x z 1:=straight sc u x _
  have next : Stated z S r g q.t (q.mate q.t) q.run :=
    ⟨a.left,a.right,a.stem,a.gate,a.tip,a.mate,
      a.source.copy (fun i l _=>set_ne _ _ (by omega))⟩
  have hold (i : Nat) (v : i<10 ∨ 42≤i) : z.index i=x.index i:= set_ne _ _ (by omega)
  simp only [BoardCalendar.orient,BoardCalendar.itinerary]
  by_cases on : x.index 36≠0
  · have live:=ok.mp on
    unfold ForestLine.Touch at live
    rw [ite_eq_left live,ite_eq_left live]
    have nt : ¬test z (.le 36 39):=by change ¬x.index 36≤0;omega
    have op : Runs sc u (block []) z z 0 := straight sc u z _
    exact ⟨z,S,(h.seq (Runs.no nt op reroute)).mono (by omega),
      ⟨fun i l _=>hold i l,rfl,rfl,rfl,rfl⟩,.inl rfl,next⟩
  have gone:=mt ok.mpr on
  unfold ForestLine.Touch at gone
  rw [ite_eq_right gone,ite_eq_right gone]
  have nt : test z (.le 36 39):=by change x.index 36≤0;omega
  obtain ⟨y,c,d,n⟩:=rerouteRun sc u next lo dim size
  exact ⟨y,S+3*N,(h.seq (Runs.yes nt c (block []))).mono (by omega),
    ⟨fun i l p=>(d.keep i l p).trans (hold i l),d.field,d.val,d.res,d.same⟩,.inr rfl,n⟩

#print axioms orientRun
end Arm

end PortOwnerView

