import PortOwnerGhost
import BoardChronicleSeats
/-! The raw even-owner selector scans all exposed units including silent bare pairs. Its aggregate fee is paid by real historical children, not by counting only the visible Door itinerary. -/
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


open PortChart.Exit (Ports Plain Station graph Topology)
open PortChart.Exit.Reopen (Shell bud tip headKey block marker cabin cabin_iff Top)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open PortChart.Exit.Station (forgetKey)
open ParityConnectGate (Below Laminar)
variable {V C p : Nat} {g g₁ : Shelf F} {s : Frontline F P}
variable [Field F] [DecidableEq F]

open PortChart.Exit.Chronicle (FullSeat AllSeats dust)
open PortChart.Exit.Reopen (indexed)
variable {row : Nat→Nat} {records records₁ : PortLedger.Record}

def selected (w : Books P) (k : Nat) (row : Nat→Nat) (i : Nat) :=
  decide (i%2=0 ∧ i≠tip w k ∧ w.sets k i=true ∧
    (row i=0 ∨ row i=1+i ∨ row i=2+i))
def seats (N : Nat) (w : Books P) (k : Nat) (row : Nat→Nat) :=
  (List.range N).filter (selected w k row)

theorem selected_iff : selected w k row i=true ↔
    i=2*unpack i (row i) ∧ i≠tip w k ∧ w.sets k i=true := by
  rw [selected,decide_eq_true_eq,unpack]
  constructor
  · rintro ⟨lo,no,on,eq⟩
    exact ⟨by split <;>omega,no,on⟩
  rintro ⟨eq,no,on⟩
  split at eq <;>exact ⟨by omega,no,on,by omega⟩

theorem selection : i∈seats N w k row ↔ i<N ∧ i=2*unpack i (row i) ∧
    i≠tip w k ∧ w.sets k i=true := by
  simp only [seats,List.mem_filter,List.mem_range,selected_iff]

structure Geometry (u : Input F P) (g g₁ : Shelf F) (w : Books P) (k N : Nat)
    (row : Nat→Nat) : Prop where
  before : Shell u g w
  after : Shell u g₁ (forgetKey w k)
  top : Top w k
  nd : w.cs.Nodup
  even : u.m%2=0
  small : ∀i∈g.axes,i<N
  subset : g₁.axes⊆g.axes
  scope : ∀i,w.sets k i=true→i≠tip w k→i∈g₁.axes
  gone : tip w k∉g₁.axes
  raw : ∀i<N,Reveal w k i (row i)

variable (a₀ : Geometry u g g₁ w k N row)
include a₀

theorem Geometry.axis (p : i∈seats N w k row) : i∈g₁.axes :=
  a₀.scope i (selection.mp p).2.2.2 (selection.mp p).2.2.1

theorem Geometry.head (hi : i<N) (on : w.sets k i=true) :
    row i=code ((headKey (forgetKey w k) i).map (bud w)) :=
  (a₀.raw _ hi).exact a₀.before a₀.after a₀.nd a₀.top on

theorem Geometry.full (p : i∈seats N w k row) : FullSeat u w k i := by
  obtain ⟨hi,sel,no,on⟩:=selection.mp p
  refine ⟨by omega,no,on,?_⟩
  by_cases z : row i=0
  · apply Or.inr
    have e : headKey (forgetKey w k) i=none := by
      have y:=a₀.head hi on
      cases v : headKey (forgetKey w k) i with
      | none => rfl
      | some j =>
        rw [v,z] at y
        change 0=1+bud w j at y
        omega
    refine ⟨(indexed a₀.even).mp (a₀.after.freeReal (a₀.axis p) e),?_⟩
    intro j h
    have y:=List.find?_eq_none.mp e j (a₀.nd.mem_erase_iff.mpr ⟨h.ne,h.key⟩)
    cases r : w.sets j i with
    | false=>rfl
    | true=>exact False.elim (y (cabin_iff.mpr (.inl r)))
  obtain ⟨j,c,b⟩:=(a₀.raw _ hi).origin z
  have r:=(a₀.raw _ hi).hit j c b
  rw [unpack,ite_eq_right z] at sel
  exact .inl ⟨j,c,by omega⟩

theorem Geometry.billed (e : AllSeats u w k records records₁) :
    dust records₁ + (seats N w k row).length≤dust records :=
  e _ (List.nodup_range.filter _) (fun _ p=>a₀.full p)

#print axioms Geometry.billed

end PortOwnerView

