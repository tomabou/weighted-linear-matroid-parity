import PortZeroPriority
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
def moved (prior : PortRosterBootPC.Ready tab price D z) (δ : Lex P) : Sample F P :=
  {prior.toSorted.sample with s:=prior.toSorted.sample.s.tick δ}

theorem Hold.renew (f : Hold x y) (wide : 128≤header tab)
    (h : Renew prior δ x trees) : Renew prior δ y trees := by
  have g := f.protect (R:=z.index 2) (u:=D.u) wide
  have ar := h.arena
  refine ⟨g.arena ar,g.signed ar h.signed,g.prepared ar h.active,
    (f.keep 1 (by unfold fixed;decide) (by decide)).trans h.dim,
    ?_,f.banks h.heap,(f.keep 27 (by unfold fixed;decide) (by decide)).trans h.first,
    by rw [f.keep 30 (by unfold fixed;decide) (by decide)];exact h.last,
    h.live,h.openChart,g.session ar h.armed⟩
  rw [←h.time]
  unfold PortIndexPacket.price
  rw [f.val (i:=12) (by decide),f.val (i:=12+1) (by decide)]

theorem renewedAccount (h : Renew prior δ x trees) (wide : 128≤header tab) :
    Account tab D.u (z.index 2) (panel D) (pulse prior δ) (base tab D) x := by
  have exactM : ∀ i j,eval (panel D) i j=(pulse prior δ).shelf.M i j := by
    intro i j;rw [panel,FiveStore.initial_exact];exact congrFun (congrFun (startupCell prior.toSorted).symm i) j
  refine ⟨wide,h.arena,h.active.resident.buffer,?_,?_,?_⟩
  · rw [Nat.mul_assoc,←Nat.pow_two]
    exact Nat.mul_le_mul_left _ (FiveBound.width_cover D.u.n)
  · intro i m
    exact Nat.lt_of_lt_of_le (List.mem_range.mp ((full prior.toSorted).mem_iff.mpr m)) D.dim
  exact encoding (sample:=moved prior δ) h.heap (launchOriented prior.toSorted)
    (fun i _ j _=>exactM i j)

theorem sizeAfter (h : Renew prior δ x trees) :
    depth (trees true true)≤PortDeadlineBudget.height (physical D.u.n) := by
  apply Nat.le_trans (h.heap.bank true true).height
  apply Nat.succ_le_succ
  apply FiveIndexCost.monotone
  apply Nat.le_trans (List.length_filter_le _ _)
  have size : prior.toSorted.sample.shot.task.xs.length=PortController.span D.u := by
    have same := (prior.toSorted.sample.perm.trans (full prior.toSorted).symm).length_eq
    rw [List.length_range] at same
    exact same
  change prior.toSorted.sample.shot.task.xs.length≤_
  rw [size]
  exact Nat.le_trans D.dim (Nat.le_mul_of_pos_right _ (Nat.mul_pos (by decide : 0<64) D.positive))

theorem limitsAfter (h : Renew prior δ x trees) :
    40*D.N+11+(1+pathCost tab D.u.n (trees true true) (countLow D))≤
      D.N*packet tab D.u.n := by
  have d := sizeAfter h
  have le : salary tab D.u.n (trees true true)+8≤packet tab D.u.n := by
    unfold salary packet PortScanTariff.readFee;omega
  have p : 68≤packet tab D.u.n := by unfold packet;omega
  have m := D.m
  have n := D.positive
  have count : countLow D+48*D.u.n≤D.N := by unfold countLow Job.N;omega
  have charged := Nat.mul_le_mul_right (packet tab D.u.n) count
  rw [Nat.add_mul] at charged
  have baseFee := Nat.mul_le_mul_left (48*D.u.n) p
  have cap := Nat.mul_le_mul_left (countLow D) le
  change 40*(64*D.u.n)+11+(1+(_*(_+8)+1))≤_
  omega


theorem renewedBank (h : Renew prior δ x trees) :
    Senders (pulse prior δ) true (base tab D) (trees true true) :=
  fromBank (sample:=moved prior δ) h.heap (launchOriented prior.toSorted) h.live true

theorem rangeAfter (h : Renew prior δ x trees) : 101≤z.index 2 := by
  have m : 0∈(moved prior δ).shot.task.xs :=
    prior.toSorted.sample.perm.symm.subset (lowPlace prior.toSorted
      (by unfold countLow;have := D.positive;omega))
  have e := (h.heap.words.small 0 m)
  omega

#print axioms renewedAccount
#print axioms Hold.renew
#print axioms renewedBank
end PortZero
