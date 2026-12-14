import BoardChroniclePeel
import BoardChronicleMetered
import PortChartReleaseJournal
import PortScanTariff

/-! Append tickets for actual detector and ownership scans, and recover
the support projection by decoding the appended rail alone. The execution
store and its reset count are unchanged by this accounting operation. -/
namespace PortEpoch.Physical.Door
open Lean.Grind ParityCode ParityPrice
open FiveStore (Store)
open PortChart.Exit (Books)
open PortChart.Exit.Chronicle (dust AllSeats FullSeat AllChildren)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open PortController (grand)
open PortLedger (Record)
open PortBill (physical)
open PortPrefix (Book Extends size spent diff)
open PortPivotBook (held)
open TensorBlocks (Table)
open FiveBound (width)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {F P:Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u:Input F P} {w:Books P} {d e:Record} {M k N n i j a b c:Nat} {s:Store F}
  {V W:Book F P} {xs ys zs:List Ticket}

def grid (put:Nat→Nat→Ticket) (keys:List Nat) (N:Nat) :=
  keys.flatMap (fun k=>(List.range N).map (put k))

theorem gridSize (put:Nat→Nat→Ticket) (keys:List Nat) (N:Nat) :
    (grid put keys N).length=keys.length*N := by
  induction keys with
  | nil=>simp [grid]
  | cons a l ih=>
    simp only [grid,List.flatMap_cons,List.length_append,List.length_map,List.length_range,
      List.length_cons,Nat.succ_mul] at *
    omega

theorem gridValid (put:Nat→Nat→Ticket) (h:∀i j,Ticket.valid M (put i j))
    (keys:List Nat) (N:Nat) :
    ∀z∈grid put keys N,Ticket.valid M z := by
  intro z mz
  obtain ⟨i,_,hi⟩:=List.mem_flatMap.mp mz
  obtain ⟨j,_,rfl⟩:=List.mem_map.mp hi
  exact h i j

theorem gridSilent (put:Nat→Nat→Ticket) (h:∀i j,Ticket.support (put i j)=none)
    (keys:List Nat) (N:Nat) :
    (grid put keys N).filterMap Ticket.support=[] := by
  induction keys with
  | nil=>rfl
  | cons a l ih=>
    simp only [grid,List.flatMap_cons,List.filterMap_append,List.filterMap_map,
      Function.comp_def,h] at ih ⊢
    simp [ih]

def readBook (n:Nat) (V:Book F P) (xs:List Ticket) : Book F P :=
  {V with log:={V.log with queries:=V.log.queries++xs.map (Ticket.pack (physical n))}}

theorem readStored (h:held n V s) : held n (readBook n V xs) s := h

theorem readExtends (n:Nat) (V:Book F P) (xs:List Ticket) :
    Extends V (readBook n V xs) ∧ size (readBook n V xs)=size V+xs.length := by
  refine ⟨⟨rfl,List.prefix_refl _,⟨_,rfl⟩,List.prefix_refl _,List.prefix_refl _⟩,?_⟩
  simp only [size,readBook,List.length_append,List.length_map]
  omega

theorem readScan (n:Nat) (V:Book F P) (xs:List Ticket) :
    (spent n (readBook n V xs)).scan=(spent n V).scan+xs.length := by
  simp only [readBook,spent,PortPrefix.tab,PortBill.invoice,PortBill.visits,
    List.length_append,List.length_map]
  omega

theorem enrich (ext:Extends V W) (amount:V.log.queries.length+i≤W.log.queries.length)
    (step:V.log.outer.length<W.log.outer.length) :
    physical n+i ≤ (diff (spent n W) (spent n V)).scan := by
  have jobs:FiveBill.touches V.log.edits ≤ FiveBill.touches W.log.edits :=
    PortPrefix.sum_more _ ext.edits
  have out:FiveScanCost.total V.log.outer ≤ FiveScanCost.total W.log.outer :=
    PortPrefix.sum_more _ ext.outer
  have inn:FiveScanCost.total V.log.inner ≤ FiveScanCost.total W.log.inner :=
    PortPrefix.sum_more _ ext.inner
  have len:=ext.edits.length_le
  have count:=Nat.mul_le_mul_left (physical n) (Nat.add_le_add step ext.inner.length_le)
  simp only [Nat.mul_add,Nat.mul_succ] at count
  simp only [spent,PortPrefix.tab,PortBill.invoice,PortBill.visits,diff,Nat.mul_add]
  omega

theorem withoutMask (good:∀z∈xs,Ticket.valid N z) (keys:List Nat) (r:Nat) :
    probes N ((grid Ticket.mask keys r++xs).map (Ticket.pack N))=xs.filterMap Ticket.support := by
  have valid:∀z∈grid Ticket.mask keys r++xs,Ticket.valid N z:=by
    intro z mz
    exact (List.mem_append.mp mz).elim (gridValid (M:=N) Ticket.mask (fun _ _=>trivial) _ _ z) (good z)
  rw [projection valid,List.filterMap_append,gridSilent Ticket.mask (fun _ _=>rfl),List.nil_append]

theorem withoutOwners (good:∀z∈xs,Ticket.valid N z) (keys:List Nat) :
    probes N ((xs++grid Ticket.owner keys N).map (Ticket.pack N))=xs.filterMap Ticket.support := by
  have valid:∀z∈xs++grid Ticket.owner keys N,Ticket.valid N z:=by
    intro z mz
    exact (List.mem_append.mp mz).elim (good z) (gridValid (M:=N) Ticket.owner (fun _ _=>trivial) _ _ z)
  rw [projection valid,List.filterMap_append,gridSilent Ticket.owner (fun _ _=>rfl),List.append_nil]

/-- Independent inequalities against *one* decrease, not three
sums against the same already-spent unit. The peel contributes ≤7N
per tile. The two bitmap sweeps cost at most one N each. -/
theorem combine (tiles:dust e+a≤dust d)
    (children:dust e+b≤dust d) (owners:dust e+c≤dust d)
    (scalar:xs.length≤7*N*a+17*N) (bits:ys.length≤b*N)
    (redraw:zs.length≤c*N) {extra:Nat} (limit:extra≤25*N) :
    let m:=dust d-dust e
    dust e+m≤dust d ∧ ys.length+xs.length+extra+zs.length≤42*N+10*m*N := by
  let m:=dust d-dust e
  have l:=Nat.mul_le_mul_right N (show a≤m by unfold m;omega)
  have p:=Nat.mul_le_mul_right N (show b≤m by unfold m;omega)
  have q:=Nat.mul_le_mul_right N (show c≤m by unfold m;omega)
  rw [Nat.mul_assoc,Nat.mul_comm N] at scalar
  change dust e+m≤dust d ∧ _≤42*N+10*m*N
  refine ⟨by unfold m;omega,?_⟩
  rw [Nat.mul_assoc 10]
  omega

#print axioms gridSize
#print axioms enrich
#print axioms withoutMask
#print axioms withoutOwners
#print axioms combine
end PortEpoch.Physical.Door
