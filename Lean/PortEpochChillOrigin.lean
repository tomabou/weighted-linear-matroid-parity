import PortEpochSelectCache
import PortEpochColdInit
import PortEpochStripeResult
import PortEpochFreshRange
import BoardChronicleMirrorStart
import PortOwnerReset

/-! Before the first operation on a compact chart, physical and
logical owner names agree. No claim of such equality is used after a split. -/
namespace PortEpoch.Later.Chill
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key read block
open PortBill (physical)
open TensorBlocks (Table)
open StencilPort (header)
open ForestLine.Executable (Desk Shelf Frontline)
open PortOwnerView (AwakeView)
open PortPrefix (Book)
open PortRoster (Roster)
open FiveStore (Store eval)
open FiveBound (width)
open PortScanArena (Arena)
open PortGauge.Trim.Yard (vault Fenced allocate)
open PortChart.Exit (Books Harvest Mirror reserve graph)
open PortChart.Exit.Compact (capacity Indexed accounts)
open PortChart.Exit.RoundState.Rotor (Sheet Ready)
open PortController (grand span)
open PortSeat (Restocked compact goods packed)
open PortLedger (Record cuts)
open BoardCalendar (Sample Log)
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y z v : Ctrl F P} {t : Table}
  {i j k n A B T R : Nat} {xs ys zs : List Nat} {a d : Desk F P}
  {V W : Book F P} {s : Store F} {r : Roster} {ms ds : Nat→Option Nat}
  {num past : Nat→Nat} {w : Books P}
  {E:Record} {label:Nat→Nat} {pts:List (Sample F P)} {l:Log F P}
  {g:Awake t sc u V x} {bid:PortPivot.Bid} {h:Harvest F P}
  {routes:Nat→List Nat} {storage:Nat→Nat→List Nat}
  {b:Shelf F} {sheet:Sheet F P}
open PortChart.Exit.Reopen (stage)
open PortChart.Exit (Vault)
open ParityPrice (Lex)

structure Dense (u:Input F P) (b:Shelf F) (w:Books P) : Prop where
  axes : b.axes.Perm (List.range (2*(grand u+w.cs.length)))
  keys : w.cs=List.range w.cs.length
  first : ∀k∈w.cs,(w.link k).1=2*(grand u+k)

theorem dense (ok:h.Restart sc u routes) :
    Dense u (compact u h routes).desk.shelf (goods u h) := by
  have pack : Indexed (span u) (PortChart.Exit.Reopen.Gauge.Heritage.post h routes)
      (PortChart.Exit.reserve h.board):=Indexed.station ok.present.base ok.present.even
  have len : (goods u h).cs.length=(PortChart.Exit.reserve h.board).cs.length:=
    (congrArg List.length pack.dense.2).trans List.length_range
  have eq : 2*grand u=span u:=PortController.totalColumns u ok.present.even
  refine ⟨?_,?_,?_⟩
  · rw [len,show 2*(grand u+(PortChart.Exit.reserve h.board).cs.length)=
        capacity (span u) (PortChart.Exit.reserve h.board) from by unfold capacity;omega]
    exact pack.dense.1
  · rw [len];exact pack.dense.2
  · intro k m
    have h₀:(goods u h).cs=List.range (PortChart.Exit.reserve h.board).cs.length:=pack.dense.2
    have lt: k<(PortChart.Exit.reserve h.board).cs.length:=List.mem_range.mp (h₀ ▸ m : k∈List.range _)
    have pr:(goods u h).link k=(span u+2*k,span u+2*k+1):=pack.card lt
    rw [pr];dsimp only;omega

namespace Pre
open PortChart.Exit.Reopen
variable {origin:Lex P}
theorem assignedAt (p:Dense u b w) (v:Vault sc u b w) (even:u.m%2=0) (live:i∈b.axes) :
    2*block u w i∈b.axes ∧ block u w (2*block u w i)=block u w i := by
  cases h₀ : headKey w i with
  | none =>
    have low:=freeBound v even live h₀
    have eq : block u w i=i/2:=by rw [block,h₀]
    refine ⟨p.axes.mem_iff.mpr (List.mem_range.mpr (by omega)),?_⟩
    rw [eq];exact (ownerReal v even low).trans eq
  | some k =>
    have top:=topAt v h₀
    have small:=List.mem_range.mp (show k∈List.range w.cs.length from p.keys ▸ top.1)
    have gate:=gateSide v top.1
    have eq:block u w i=grand u+k:=by rw [block,h₀]
    refine ⟨p.axes.mem_iff.mpr (List.mem_range.mpr (by omega)),?_⟩
    rw [eq,←p.first k top.1]
    exact (blockAt v even (p.axes.mem_iff.mpr (List.mem_range.mpr
      (by rw [p.first k top.1];omega)))).mpr ((headKey_iff v).mpr ⟨top,gate.1⟩)

theorem view (p:Dense u b w) (v:Vault sc u b w) (even:u.m%2=0) :
    let s:=stage u b w origin routes
    AwakeView s.desk s.desk s.mark s.mark := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,fun i m=>(assignedAt p v even m).1,
    fun i m=>(assignedAt p v even m).2,fun _ _ _ _ h=>h,fun _ _ _=>rfl,fun _ _ _=>rfl,
    fun _ _=>rfl,?_⟩
  intro k j h₀
  obtain ⟨r,top,rfl,rfl⟩:=markerAt v h₀
  exact ⟨budAxis v top.1,topBlock v top⟩
end Pre

#print axioms Pre.view
#print axioms dense
end PortEpoch.Later.Chill
