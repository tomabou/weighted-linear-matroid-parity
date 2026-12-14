import PortScanMask
import PortScanSpace
import PortScanRecovered
import PortRecordExterior

/-! A compositional non-aliasing contract for scans. Only the exchange
scratch below R, the dedicated arena and fixed low working registers may
be overwritten. In particular this closes the buffer/arena invariant
after actual four-class sorting, not by an abstract sorted list. -/
namespace PortScanArena
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical lines)
open PortFreshBank (top base cap Space before Loaded Meter Session)
open StencilPort (header)
open StencilStartup (directory)
open StencilRelink (Buffer)
open TensorBlocks (Table)
open FiveBound (width)
open PortPivot (phase2 Bid)
open PortRoster (Roster Layout Encoded)
open PortPrefix (Book)
open PortWalkPath (Prepared)
open PortRawPath (Resident)
open PortLedger (Record)
open BoardCalendar (Log)
open PortFreshPairs (queue)
open RollKernel (Recipe)

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable {F P : Type} {u : Input F P} {t : Table} {x y z : Ctrl F P}
    {i j p n w N R : Nat} {s : FiveStore.Store F} {d : Bid} {L : Labels}
    {v : Book F P} {e : Record} {q : Log F P} {r : Roster} {xs B C : List Nat}

open PortRecordStart (Exterior output roles)

/-- The mixed field tape is protected above the three machine scratch
cells. Low index registers 7,8 are legal scratch for raw reads. -/
structure Protected (t : Table) (u : Input F P) (R : Nat) (x y : Ctrl F P) : Prop where
  idx : ∀ i, (i<7 ∨ i=9 ∨ header t≤i) → (i<queueBase t u ∨ positions t u≤i) →
    (i<R ∨ limit u.n R≤i) → y.index i=x.index i
  mem : ∀ i, 3≤i → y.field i=x.field i
  val : ∀ i, 16≤i → i<R → y.value i=x.value i
  res : y.result=x.result

theorem Protected.refl (t : Table) (u : Input F P) (R : Nat) (x : Ctrl F P) :
    Protected t u R x x :=
  ⟨fun _ _ _ _=>rfl,fun _ _=>rfl,fun _ _ _=>rfl,rfl⟩

theorem Protected.trans (f : Protected t u R x y) (g : Protected t u R y z) :
    Protected t u R x z :=
  ⟨fun _ a b c=>(g.idx _ a b c).trans (f.idx _ a b c),
    fun _ a=>(g.mem _ a).trans (f.mem _ a),
    fun _ a b=>(g.val _ a b).trans (f.val _ a b),g.res.trans f.res⟩

theorem band (n R : Nat) : R+512*physical n≤limit n R := by
  by_cases e : n=0
  · subst n;exact Nat.le_add_right _ _
  have := fit (n:=n) (by omega) (L:=0) (Q:=0) (by omega) (by omega)
  unfold limit
  omega

theorem Protected.ofExterior (wide : 128≤header t)
    (f : Exterior t u R x y) : Protected t u R x y := by
  refine ⟨?_,fun i _ => congrFun f.field i,fun _ _ a=>f.vals _ (.inl a),f.res⟩
  intro i a b c
  have := order t u
  have fee := band u.n R
  have off : positions t u=queueBase t u+128*u.n := by
    have e := (order t u).2.2.2.1
    unfold physical at e; omega
  apply f.keep i (by omega) (by unfold output roles;omega)
  unfold physical at fee;omega

theorem Protected.packet {start stop : Nat} (wide : 128≤header t) (a : R≤start)
    (b : stop≤limit u.n R)
    (idx : ∀ i, i<50 ∨ 100≤i ∧ (i<start ∨ stop≤i) → y.index i=x.index i)
    (val : ∀ i, i≠8 → i≠9 → y.value i=x.value i) (mem : y.field=x.field)
    (res : y.result=x.result) : Protected t u R x y :=
  ⟨fun _ lo _ hi =>idx _ (by omega),fun i _=>congrFun mem i,
    fun _ lo _=>val _ (by omega) (by omega),res⟩

theorem Protected.strong (h : Protected t u R x y) (bound : top t u+8≤R) :
    y.index (header t+1)=x.index (header t+1) ∧
    y.index (header t)=x.index (header t) ∧
    y.index (top t u)=x.index (top t u) ∧
    y.index (top t u+1)=x.index (top t u+1) := by
  have := below t u
  have := order t u
  exact ⟨h.idx _ (by omega) (by omega) (by omega),h.idx _ (by omega) (by omega) (by omega),
    h.idx _ (by omega) (by omega) (by omega),h.idx _ (by omega) (by omega) (by omega)⟩

theorem Protected.arena (h : Protected t u R x y) (p : Arena t u R x) :
    Arena t u R y := by
  obtain ⟨b,_,f,l⟩ := h.strong p.above
  exact ⟨p.above,by rw [b];exact p.safe,f.trans p.first,l.trans p.last⟩

theorem Protected.mask (h : Protected t u R x y) (p : Arena t u R x) :
    Masked t u x y := by
  have := below t u
  have hi := p.above
  exact ⟨Nat.le_of_eq (h.strong hi).1.symm,
    fun i lo ub split =>h.idx _ (by omega) split (by omega),h.res⟩

variable [Field F] [DecidableEq F]

omit [DecidableEq F] in
theorem Protected.buffer (h : Protected t u R x y) (p : Arena t u R x)
    (b : Buffer t s (physical u.n) (width u.n) (directory t u.n) (tape x)) :
    Buffer t s (physical u.n) (width u.n) (directory t u.n) (tape y) := by
  apply StencilPivotWindow.keep b
  · intro i c
    have base := p.safe
    have high := p.above
    have low := p.bounds.2
    have := below t u
    have := order t u
    change i<7 ∨ i=9 ∨ (header t≤i ∧ i<key t u.n) ∨ x.index (header t+1)≤i at c
    have := before t u
    exact h.idx i (by omega) (by omega) (by omega)
  exact h.mem

theorem Protected.prepared (h : Protected t u R x y) (p : Arena t u R x)
    (m : Prepared t u d L v s x r q xs e) : Prepared t u d L v s y r q xs e :=
  (h.mask p).prepared m (h.buffer p m.resident.buffer)

variable [IntModule P] [LE P]

omit [DecidableEq F] in
theorem Protected.session {I : Type} {A : I→Nat→F} {rs : List I} {E : List Nat}
    {f : ForestLine.Executable.Frontline F P} {sc : Scalars P}
    (h : Protected t u R x y) (p : Arena t u R x)
    (m : Session t u e sc A rs E q f x xs) : Session t u e sc A rs E q f y xs :=
  (h.mask p).session m ((h.strong p.above).2.1.trans m.ready.space.dim)

variable [DecidableLE P] {D : Job F P}

theorem Protected.signed (h : Protected t D.u R x y) (p : Arena t D.u R x)
    (saved : Signed D x) : Signed D y := by
  have := order t D.u
  have := p.above
  have := PortLaunch.Records.apart t D
  have dim : D.N=physical D.u.n := rfl
  intro i hi
  rw [h.val _ (by unfold Job.bank;omega) (by unfold Job.bank;omega),
    h.val _ (by unfold Job.bank;omega) (by unfold Job.bank;omega)]
  exact saved i hi

#print axioms Protected.ofExterior
#print axioms Protected.prepared
#print axioms Protected.session
#print axioms Protected.signed
end PortScanArena

