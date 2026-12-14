import PortZeroOpen

/-! Unconditional launch-side zero-contact test, including the ordered
column walk. No input oracle; no extra arena; no postulated readiness.
On a miss all cold-scene setup remains valid, in particular register 87. -/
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

def cold (tab : Table) := gate tab ;;ₚ stride tab true

structure Checked (prior : PortRosterBootPC.Ready tab price D z)
    (trees : Trees) (x y : Ctrl F P) : Prop where
  ok : Prepared prior y trees
  kept : Hold x y
  found : answer y=((axisDesk tab D z).discover).map (PortScanLift.edge (base tab D))

theorem coldRun (h : Prepared prior x trees) (wide : 128≤header tab) :
    ∃ y, Runs D.sc D.u (cold tab) x y (D.N*packet tab D.u.n) ∧
      Checked prior trees x y := by
  have dim : x.index 1=64*D.u.n := h.chart.first.resident.buffer.live.factors.dim
  have lo : 101≤z.index 2 := (PortSeedPair.ready h.toReady).low
  obtain ⟨v,g,f,rootEq,begin,stop⟩ := locate D.sc (u:=D.u) dim h.heap.high lo wide
    h.chart.first.resident.banks.manifest.pairs D.cap
  have bindings := h.heap.bank true true
  have held := account h wide
  have live := bindings.live.transport (c:=v.index) (fun _ l _=>f.above l)
  change Resident _ _ v.index _ (x.index (top (z.index 2) D.u.n-1)) at live
  rw [←rootEq] at live
  have exactBank := fromBank (sample:=prior.toSorted.sample) h.heap held.enc.orient
    prior.toSorted.valid true
  obtain ⟨y,r,w,q⟩ := strip prior.toSorted (held.next f) live exactBank
    (((f.banks h.heap).bank true true).ordered) (begin.trans h.heap.pointer)
    (by rw [stop,h.heap.pointer,countLow,D.launch];omega)
  have keep := f.trans w.hold
  refine ⟨y,(g.seq r).mono (limits h),keep.cold wide h,keep,?_⟩
  have no : (axisDesk tab D z).meet=none := prior.toSorted.noMeet
  rw [q,post,no];rfl

theorem Checked.empty (h : Checked prior trees x y) :
    y.index 92=0 ↔ (axisDesk tab D z).discover=none := by
  have hit := h.found
  unfold answer pair at hit
  constructor
  · intro miss
    cases e : (axisDesk tab D z).discover with
    | none => rfl
    | some k =>
      simp only [miss,↓reduceIte,e,Option.map_some] at hit
      contradiction
  intro miss
  rw [miss,Option.map_none] at hit
  split at hit
  · assumption
  contradiction

theorem Checked.contact (h : Checked prior trees x y)
    (d : (axisDesk tab D z).discover=some (i,j)) :
    y.index 92=ptr (base tab D) i ∧ y.index 42=ptr (base tab D) j := by
  have hit := h.found
  rw [d] at hit
  unfold answer pair at hit
  split at hit
  · contradiction
  simpa only [Option.map_some,Option.some.injEq,PortScanLift.edge,Prod.mk.injEq] using hit

#print axioms coldRun
#print axioms Checked.empty
#print axioms Checked.contact
end PortZero
