import PortZeroAfter

/-! Exact receiver priority after the positive shift. -/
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

omit [LE P] [DecidableLE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem afterMap (a : Desk F P) (p : Nat) (xs : List Nat) :
    first (offer a p) (xs.map (ptr p)) = first (expected a p) xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.map_cons,first,first,offer,PortScanLift.name,ih]

theorem filterAfter (prior : PortRosterBootPC.Ready tab price D z) (δ : Lex P)
    (xs : List Nat) :
    first (expected (pulse prior δ) p)
      (xs.filter (fun j=>decide ((pulse prior δ).s.g.role j=.idle))) =
    first (expected (pulse prior δ) p) xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.filter_cons,first]
    split
    · rw [first,ih]
    next n =>
      have no : expected (pulse prior δ) p i=none := by
        apply Decidable.byContradiction
        intro e
        obtain ⟨_,_,w⟩ := hitAfter e
        exact n (decide_eq_true w)
      rw [no];exact ih

theorem orderAfter (prior : PortRosterBootPC.Ready tab price D z) (δ : Lex P) :
    links (expected (pulse prior δ) p (highA D))
      (links (expected (pulse prior δ) p (highB D))
        (first (expected (pulse prior δ) p) (List.range (countLow D)))) =
    ((pulse prior δ).discover).map (PortScanLift.edge p) := by
  let a := pulse prior δ
  have cols : a.shelf.cols = highA D ::
      (highB D :: (nonbasis D.u).erase (PortPivot.lead D.u D.d.line)).erase
      (PortPivot.trail D.u D.d.line) := by
    change (axisDesk tab D z).shelf.cols=_
    rw [startupCols prior.toSorted];rfl
  have row : a.shelf.rows=PortPivot.trail D.u D.d.line :: PortPivot.lead D.u D.d.line ::
      PortPivot.residual D.u D.d := by
    change (axisDesk tab D z).shelf.rows=_
    rw [startupRows prior.toSorted,PortPivot.target_B D.even D.offer]
  have trail : PortPivot.trail D.u D.d.line∈a.shelf.rows := by rw [row];simp
  have lead : PortPivot.lead D.u D.d.line∈a.shelf.rows := by rw [row];simp
  have tail : first (expected a p) (dc (units D.u)) =none := by
    apply firstSilent
    intro i m
    obtain ⟨⟨k,j⟩,mk,rfl⟩ := List.mem_map.mp m
    obtain ⟨r,_,same⟩ := List.mem_map.mp mk
    have e := congrArg Prod.snd same
    change SinglePortStart.root D.u r+1=j at e
    subst j;exact darkAfter prior δ r
  have ne : highB D≠PortPivot.trail D.u D.d.line := by
    have := (low_labels D.even D.offer.line).2
    unfold highB SinglePortStart.root;omega
  have both (l : Nat) (xs : List Nat) :
      first (expected a p) (l::xs)=links (expected a p l) (first (expected a p) xs) := by
    rw [first];cases expected a p l <;> rfl
  have rightUnit (o : Outcome) : links o none=o := by cases o <;> rfl
  change _=(a.probe .idle).map _
  rw [←byRole,←firstAppend,lanes,lanes,←List.map_append,audienceEq,afterMap,
    Desk.domain,filterAfter prior δ,Shelf.axes,firstAppend,
    firstSilent _ _ (fun _ mem=>rowAfter (prior:=prior) (δ:=δ) mem)]
  change _=first (expected a p) a.shelf.cols
  rw [cols,List.erase_cons_tail (by simpa using ne),both,both,
    firstErase _ _ (rowAfter (prior:=prior) (δ:=δ) trail),
    firstErase _ _ (rowAfter (prior:=prior) (δ:=δ) lead),nonbasis,ordinaryLabels _ D.even,
    firstAppend,tail,rightUnit]
  rfl

theorem shiftedLaw (h : Renew prior δ y trees)
    (enc : Encoding (panel D) (pulse prior δ) x p)
    (send : Senders (pulse prior δ) true p t) (place : j∈(pulse prior δ).shelf.axes) :
    Law (panel D) x true t (ptr p j) (expected (pulse prior δ) p j) := by
  rcases List.mem_append.mp place with r|c
  · rw [rowAfter (prior:=prior) (δ:=δ) r]
    intro q e
    rcases e with ⟨rfl,_⟩|⟨hi,qm,_⟩
    · simp only [answerAt,pair,↓reduceIte]
    obtain ⟨i,plus,rfl⟩ := (send q).mp qm
    have live : i∈(pulse prior δ).shelf.axes := h.live.live plus.1
    have sp : (pulse prior δ).shelf.Sparse := h.live.sparse
    have zero : eval (panel D) i j=0 := by
      rw [panel,FiveStore.initial_exact,←startupCell prior.toSorted]
      apply Decidable.byContradiction
      intro nz
      exact Shelf.noCross sp r (sp.2 _ _ nz).2
    simp only [answerAt,allow,enc.slot i live,enc.slot j place,valAt,↓reduceIte,zero,
      true_or,pair,show ptr p i≠0 by omega]
  exact faithful enc h.live send place c

#print axioms orderAfter
#print axioms shiftedLaw
end PortZero
