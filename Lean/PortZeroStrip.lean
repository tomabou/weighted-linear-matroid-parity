import PortZeroNumeric
import PortZeroAffine

/-! The launch array may include a winning ordinary endpoint now on
the row side. Its entire matrix column is zero, and it is not a source.
Iterating it in place is therefore an exact replacement for erasing it. -/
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

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem affineRange (p i n : Nat) :
    Affine (ptr p i) ((List.range' i n).map (ptr p)) := by
  induction n generalizing i with
  | zero => exact trivial
  | succ n ih =>
    rw [List.range'_succ,List.map_cons]
    refine ⟨rfl,?_⟩
    rw [show ptr p i+2=ptr p (i+1) by unfold ptr;omega]
    exact ih _

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem consecutive (p n : Nat) : Affine p ((List.range n).map (ptr p)) := by
  rw [List.range_eq_range']
  exact affineRange p 0 n

def panel (D : Job F P) := FiveStore.initial (phase2 D.u D.d).M
def countLow (D : Job F P) := D.u.n+D.u.m

theorem lowPlace (h : Sorted tab D z) (j0 : j<countLow D) :
    j∈(axisDesk tab D z).shelf.axes := by
  exact (full h).subset (List.mem_range.mpr (by
    unfold countLow at j0;unfold PortController.span;omega))

theorem pointLaw (h : Sorted tab D z) (enc : Encoding (panel D) (axisDesk tab D z) x p)
    (send : Senders (axisDesk tab D z) true p t) (m : j<countLow D) :
    Law (panel D) x true t (ptr p j) (expected (axisDesk tab D z) p j) := by
  have place := lowPlace h m
  rcases List.mem_append.mp place with r|c
  · rw [silentRows h r]
    intro q e
    rcases e with ⟨rfl,_⟩|⟨hi,qm,_⟩
    · simp only [answerAt,pair,↓reduceIte]
    obtain ⟨i,plus,rfl⟩ := (send q).mp qm
    have live : i∈(axisDesk tab D z).shelf.axes := h.valid.live plus.1
    have sp : (axisDesk tab D z).shelf.Sparse := h.valid.sparse
    have zero : eval (panel D) i j=0 := by
      rw [panel,FiveStore.initial_exact,←startupCell h]
      apply Decidable.byContradiction
      intro nz
      exact Shelf.noCross sp r (sp.2 _ _ nz).2
    simp only [answerAt,allow,enc.slot i live,enc.slot j place,valAt,↓reduceIte,zero,
      true_or,pair,show ptr p i≠0 by omega]
  exact faithful enc h.valid send place c

theorem strip (h : Sorted tab D z) (a : Account tab D.u R (panel D) (axisDesk tab D z) p x)
    (live : Resident n b x.index t (x.index 41))
    (valid : Senders (axisDesk tab D z) true p t)
    (order : Ordered (key x) t) (start : x.index 40=p)
    (stop : x.index 39=p+2*countLow D) :
    ∃ y, Runs D.sc D.u (stride tab true) x y (1+pathCost tab D.u.n t (countLow D)) ∧
      Outer x y ∧ answer y=(post (axisDesk tab D z)).map (PortScanLift.edge p) := by
  have bounds : ∀ i∈items t,raw x i<physical D.u.n := by
    intro i m
    obtain ⟨j,e,rfl⟩ := (valid i).mp m
    have l : j∈(axisDesk tab D z).shelf.axes := h.valid.live e.1
    rw [a.enc.slot _ l];exact a.labels _ l
  let xs := (List.range (countLow D)).map (ptr p)
  have entries : ∀ i∈xs,100≤i ∧ raw x i<physical D.u.n ∧
      Law (panel D) x true t i (offer (axisDesk tab D z) p i) := by
    intro i m
    obtain ⟨j,e,rfl⟩ := List.mem_map.mp m
    have l := lowPlace h (List.mem_range.mp e)
    rw [a.enc.slot _ l,offer,PortScanLift.name]
    exact ⟨a.enc.size _ l,a.labels _ l,pointLaw h a.enc valid (List.mem_range.mp e)⟩
  have slots : Affine (x.index 40) xs := by rw [start];exact consecutive _ _
  have lo : 100≤p := a.enc.size 0 (lowPlace h (by unfold countLow;have := D.positive;omega))
  have len : xs.length=countLow D := by simp [xs]
  obtain ⟨y,c,g,out⟩ := strideRun (sc:=D.sc) a.wide a.ok a.data a.room live order bounds
    slots (by omega) (by rw [start,len,stop]) entries
  rw [len] at c
  exact ⟨y,c,g,out.trans ((allAxes h _).trans (initialOrder h p))⟩

#print axioms strip
end PortZero
