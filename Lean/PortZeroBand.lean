import PortZeroRenew
namespace PortZero
open Lean.Grind ParityCode ParityMachine
open PortChart hiding key read
open PortChart.PriceBank (regs ptrs lex read)
open ParityPrice (Lex)
open FiveScanIndex (Tree items depth)
open PortIndexPhysical (Resident)
open PortDeadlineMerge (key)
open PortIndexThreshold (limit)
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
variable {F P : Type} {x y z : Ctrl F P} {i j k n m r : Nat}
  {t l q : Tree Nat Nat} {b : Nat→Nat}

open StencilPort (header)
open StencilRelink (Buffer)
open PortScanArena (Arena Protected)
open PortBill (physical)
open StencilStartup (directory)
open FiveBound (width)
open TensorBlocks (Table)
open FiveStore (Store eval)
variable {tab : Table} {s : Store F} {row : Bool} {R : Nat}
    {u : Input F P}

open ForestLine.Executable (Desk Shelf)
open PortLaunch.Records (ptr)
open ParityGuard (Role covered)
variable {p : Nat} {a : Desk F P}

open BoardCalendar (Sample)
open PortRecordBank (Trees top start labels tag)
open PortRecordStart (Banks)
open PeelArray (Block)
variable [Field F] [IntModule P] [LE P] [DecidableLE P]
    {sample : Sample F P} {trees : Trees}

open PortScanTariff (packet)
variable [DecidableEq F] [DecidableEq P] [LT P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P] {sc : Scalars P}

open PortLaunch (Sorted desk actual roleRead readExact partition)
open PortPivot (phase2 root_lt resumeH atRoot rootCost clock phase2_passive low_labels)
open PortController (nonbasis)
open SinglePortStart (ordinaryLabels units)
open ParityLayout (dc)
open ParityGuard (Role)
variable {D : Job F P}

open PortLaunch.Records (base)
open PortCold (Prepared)
variable {price : Cmd} {prior : PortRosterBootPC.Ready tab price D z}

open PortClockShift (Renew)
open ParityPrice (Lex)
variable {δ : Lex P}

set_option linter.unusedSectionVars false
theorem stripAfter (h : Renew prior δ y trees) (a : Account tab D.u R (panel D) (pulse prior δ) p x)
    (live : Resident n b x.index t (x.index 41))
    (valid : Senders (pulse prior δ) true p t)
    (order : Ordered (key x) t) (start : x.index 40=p)
    (stop : x.index 39=p+2*countLow D) :
    ∃ y, Runs D.sc D.u (stride tab true) x y (1+pathCost tab D.u.n t (countLow D)) ∧
      Outer x y ∧ answer y=first (expected (pulse prior δ) p) (List.range (countLow D)) := by
  have bounds : ∀ i∈items t,raw x i<physical D.u.n := by
    intro i m
    obtain ⟨j,e,rfl⟩ := (valid i).mp m
    have l : j∈(pulse prior δ).shelf.axes := h.live.live e.1
    rw [a.enc.slot _ l];exact a.labels _ l
  let xs := (List.range (countLow D)).map (ptr p)
  have entries : ∀ i∈xs,100≤i ∧ raw x i<physical D.u.n ∧
      Law (panel D) x true t i (offer (pulse prior δ) p i) := by
    intro i m
    obtain ⟨j,e,rfl⟩ := List.mem_map.mp m
    have l := lowPlace prior.toSorted (List.mem_range.mp e)
    rw [a.enc.slot _ l,offer,PortScanLift.name]
    exact ⟨a.enc.size _ l,a.labels _ l,shiftedLaw h a.enc valid l⟩
  have slots : Affine (x.index 40) xs := by rw [start];exact consecutive _ _
  have lo : 100≤p := a.enc.size 0 (lowPlace prior.toSorted (by unfold countLow;have := D.positive;omega))
  have len : xs.length=countLow D := by simp [xs]
  obtain ⟨y,c,g,out⟩ := strideRun (sc:=D.sc) a.wide a.ok a.data a.room live order bounds
    slots (by omega) (by rw [start,len,stop]) entries
  rw [len] at c
  exact ⟨y,c,g,out.trans (afterMap _ _ _)⟩


theorem bandAfter (wide : 128≤header tab) (h : Renew prior δ x trees) :
    Checks D.sc D.u x (cold tab) (D.N*packet tab D.u.n)
      (first (expected (pulse prior δ) (base tab D)) (List.range (countLow D))) := by
  intro y k
  have a := k.renew wide h
  obtain ⟨v,g,f,rootEq,init,stop⟩ := locate D.sc (u:=D.u) a.dim a.heap.high (rangeAfter a) wide
    a.active.resident.banks.manifest.pairs D.cap
  have bindings := a.heap.bank true true
  have held := renewedAccount a wide
  have live := bindings.live.transport (c:=v.index) (fun _ l _=>f.above l)
  change Resident _ _ v.index _ (y.index (top (z.index 2) D.u.n-1)) at live
  rw [←rootEq] at live
  obtain ⟨w,r,b,q⟩ := stripAfter a (held.next f) live (renewedBank a)
    (((f.banks a.heap).bank true true).ordered) (init.trans a.heap.pointer)
    (by rw [stop,a.heap.pointer,countLow,D.launch];omega)
  exact ⟨w,(g.seq r).mono (limitsAfter a),f.trans b.hold,q⟩

#print axioms bandAfter
end PortZero
