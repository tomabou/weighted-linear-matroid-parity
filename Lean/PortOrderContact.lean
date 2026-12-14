import PortOrderRole
/-! The first physical pointer is above N on a hit and zero otherwise,
so a guard comparing ix92 with ix1 distinguishes the silent route
without discarding a bank or loading a mathematical constant. -/
namespace PortOrder
open Lean.Grind ParityCode ParityMachine
open PortChart hiding key read physical
open PortChart.Replay (hop hopRun jumped)
open PortPivot (phase2 lead trail)
open PortBill (physical)
open PortLaunch.Records (base ptr)
open TensorBlocks (Table)
open StencilPort (header)
open PortScanArena (Arena)
open ParityPriceDigits (count)
open PortRoster (Slot)
open ParityGuard (Role)
open ForestLine.Executable (Desk)
open FiveScanIndex (Tree items depth)
open PortRecordBank (Trees)
open PortScanTariff (packet)
open PortZero (lanes audience root)
set_option maxHeartbeats 2200000
set_option maxRecDepth 6700
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
    {i j k l n m h b d s p q N R : Nat}

open PortChart.Replay (Untouched)
open PortFreshBank (Space)
open PortRole (bank Words)
open PortClockShift (code)
open PortRecordBank (top)

open PeelArray (Block)
variable {xs ys : List Nat}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P} {D : Job F P} {a : Desk F P} {trees : Trees}

open PortController (span)
variable {row : Bool} {φ : Role}

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

open PortRole (Plan task)
open PortScanArena (Protected)
open PortRecordStart (Banks Payload)
open PortZero (Queue Market Hold)

open PortLaunch (orderedR orderedC canonicalAxes)
open PortRecordBank (start)
open PortDeadlineMerge (key)
open PortZero (Account Encoding)
open BoardCalendar (Sample)
open FiveStore (Store eval)
open StencilRelink (Buffer)
open FiveBound (width)
open StencilStartup (directory)
variable [DecidableEq P] {s : Store F}

open PortRole (Primed afterDesk)
open PortDiscoveryWake (Lit)
open ParityRectRun
open PortPrimePC (Landed)
open ParityPrice (Lex)
open PortScanArena (mark)
variable {price : Cmd} {orig : Ctrl F P} {prior : PortRosterBootPC.Ready t price D orig}
  {δ : Lex P}
open PortClip (risingDesk risingBook born purse Circuit pending)
open PortRisenCalendar (Second)
open PortScanRecovered (labels roster pool)
open PortOuterDebit (put)
open PortZeroBill (log)
open PortChart.Exit.Sweeper (Clear)
open PortZero (post)
open PortClockShift (Stable)
open ForestLine.Executable (Shelf)
open PortClip (capture)
variable {lft rgt : Nat}

def Branch (a : Desk F P) (l r b : Nat) : Prop :=
  (b=1 ∧ a.meet=some (l,r)) ∨ (b=2 ∧ a.meet=none ∧ a.discover=some (l,r))

theorem contact (v : a.LiveState sc) (f : post a=some (lft,rgt)) :
    lft∈a.shelf.axes ∧ rgt∈a.shelf.axes ∧ Branch a lft rgt (code (a.s.g.role rgt)) := by
  unfold post PortZero.links at f
  cases e : a.meet with
  | none =>
    rw [e] at f
    have d : a.discover=some (lft,rgt):=f
    obtain ⟨_,_,role,_,hit⟩ := v.discovered d
    obtain ⟨l,r⟩ := Shelf.places v.sparse hit
    exact ⟨l,r,.inr ⟨by rw [role];rfl,e,d⟩⟩
  | some p =>
    rw [e] at f
    have eq : p=(lft,rgt) := Option.some.inj f
    rw [eq] at e
    obtain ⟨⟨_,_,role⟩,_,hit⟩ := v.found e
    obtain ⟨l,r⟩ := Shelf.places v.sparse hit
    exact ⟨l,r,.inl ⟨by rw [role];rfl,e⟩⟩

theorem Observed.positions (h : Observed prior δ x i j trees)
    (f : post (afterDesk prior δ i j)=some (lft,rgt)) :
    ¬test x (.le 92 1) ∧ 128≤base t D ∧
    PortZero.answer x=some (ptr (base t D) lft,ptr (base t D) rgt) ∧
    x.index (ptr (base t D) lft+1)=lft ∧ x.index (ptr (base t D) rgt+1)=rgt := by
  have e := h.answer
  rw [f] at e
  have win : PortZero.answer x=some (ptr (base t D) lft,ptr (base t D) rgt) := e
  have l92 : x.index 92=ptr (base t D) lft := by
    unfold PortZero.answer PortZero.pair at win
    split at win
    · contradiction
    exact congrArg Prod.fst (Option.some.inj win)
  have low := PortLaunch.Records.apart t D
  have n : 64≤D.N := by unfold Job.N;have := D.positive;omega
  obtain ⟨l,r,_⟩ := contact h.circuit.session.armed.ready.live f
  have a := h.toPrimed.panel
  exact ⟨by change ¬x.index 92≤x.index 1;rw [l92,h.dim];unfold ptr base;omega,
    by unfold base;omega,win,(a.payload.read lft (a.layout.symm.subset l)).2.1,
      (a.payload.read rgt (a.layout.symm.subset r)).2.1⟩

theorem Observed.zero (h : Observed prior δ x i j trees)
    (f : post (afterDesk prior δ i j)=none) : test x (.le 92 1) := by
  have win := h.answer
  rw [f] at win
  unfold PortZero.answer PortZero.pair at win
  split at win
  · change x.index 92≤x.index 1;omega
  contradiction

structure ReadFrame (x y : Ctrl F P) : Prop where
  same : ∀ i,i≠11 → i≠36 → i≠37 → i<106 ∨ 109<i → y.index i=x.index i
  val : y.value=x.value
  field : y.field=x.field
  res : y.result=x.result

theorem joinFrame (a : Stable x z) (b : Foot z y) : ReadFrame x y :=
  ⟨fun _ d e f g=>(b.keep _ d e f).trans (a.keep _ g),b.val.trans a.val,
    b.field.trans a.field,b.res.trans a.res⟩

theorem ReadFrame.protect (f : ReadFrame x y) (wide : 128≤header t) (u : Input F P) (R : Nat) :
    Protected t u R x y :=
  ⟨fun _ a _ _=>f.same _ (by omega) (by omega) (by omega) (by omega),fun _ _=>congrFun f.field _,
    fun _ _ _=>congrFun f.val _,f.res⟩

theorem ReadFrame.plan (f : ReadFrame x y) (wide : 128≤header t)
    (h : Observed prior δ x i j trees) (r : Next h y) :
    Plan t D (orig.index 2) (afterDesk prior δ i j) y := by
  have a := h.toPrimed.panel
  have high := (PortRole.space a.arena wide).2.2
  refine ⟨r.arena,r.prepared.loaded.space,(f.same 1 (by decide) (by decide) (by decide)
    (by decide)).trans h.dim,r.prepared.resident.data,a.layout,?_,a.payload.small,?_⟩
  · intro k l
    exact (f.same _ (by unfold bank;omega) (by unfold bank;omega) (by unfold bank;omega)
      (by unfold bank;omega)).trans (h.words k l)
  intro k l
  have atLeast := PortLaunch.Records.apart t D
  have n : 64≤D.N := by unfold Job.N;have := D.positive;omega
  have low : 128≤ptr (base t D) k := by unfold base ptr;omega
  unfold PortLaunch.Records.Item
  rw [f.same _ (by omega) (by omega) (by omega) (by omega),
    f.same _ (by omega) (by omega) (by omega) (by omega),f.val]
  exact a.payload.read k l

#print axioms contact
#print axioms Observed.positions
#print axioms ReadFrame.plan
end PortOrder
