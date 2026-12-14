import PortZeroBank

/-! ABI and truth conditions of a single ordered stream. The
controller has constants for the root and stream registers only. -/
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

structure Hold (x y : Ctrl F P) : Prop where
  keep : ∀ i, fixed i → i<39 ∨ 42<i → y.index i=x.index i
  val : ∀ i, 10≤i → y.value i=x.value i
  mem : ∀ i, 3≤i → y.field i=x.field i
  res : y.result=x.result

omit [Field F] [IntModule P] [LE P] [DecidableLE P] in
theorem Outer.hold (o : Outer x y) : Hold x y :=
  ⟨fun _ l j=>o.keep _ l (by omega) (by omega),o.val,o.mem,o.res⟩

omit [Field F] [IntModule P] [LE P] [DecidableLE P] in
theorem Hold.trans (h : Hold x y) (g : Hold y z) : Hold x z :=
  ⟨fun i l j=>(g.keep i l j).trans (h.keep i l j),
    fun i l=>(g.val i l).trans (h.val i l),fun i l=>(g.mem i l).trans (h.mem i l),
    g.res.trans h.res⟩

omit [Field F] [IntModule P] [LE P] [DecidableLE P] in
theorem Hold.above (h : Hold x y) (l : 100≤i) : y.index i=x.index i :=
  h.keep _ (by unfold fixed;omega) (by omega)

omit [Field F] [IntModule P] [LE P] [DecidableLE P] in
theorem Hold.slot (h : Hold x y) (l : 43≤i) (m : i≤60) : y.index i=x.index i :=
  h.keep _ (by unfold fixed;omega) (by omega)

omit [Field F] [IntModule P] [LE P] [DecidableLE P] in
theorem Hold.prices (h : Hold x y) (l : 100≤i) : key y i=key x i := by
  unfold key;rw [h.val i (by omega),h.val (i+1) (by omega)]

omit [Field F] [IntModule P] [LE P] [DecidableLE P] in
theorem Hold.protect (h : Hold x y) (wide : 128≤header tab) : Protected tab u R x y := by
  refine ⟨?_,h.mem,fun _ j _=>h.val _ (by omega),h.res⟩
  intro i l _ _
  exact h.keep _ (by unfold fixed;omega) (by omega)

omit [IntModule P] [LE P] [DecidableLE P] in
theorem Encoding.move (h : Encoding s a x p) (g : Hold x y) : Encoding s a y p := by
  refine ⟨h.orient,h.size,fun i m=>(g.above (h.size i m)).trans (h.tag i m),?_,
    fun i m=>(g.prices (h.size i m)).trans (h.price i m),h.cell⟩
  intro i m
  have := h.size i m
  exact (g.above (show 100≤ptr p i+1 by omega)).trans (h.slot i m)

def root (row : Bool) : Nat := if row then 54 else 55
def set (r : Nat) (row : Bool) : List Atom :=
  [.mov 39 (r+1),.mov 40 r,.mov 41 (root row)]

structure Bank (a : Desk F P) (p : Nat) (row : Bool) (t : Tree Nat Nat)
    (x : Ctrl F P) : Prop where
  pool : Senders a row p t
  resident : ∃ n b, Resident n b x.index t (x.index (root row))
  sorted : Ordered (key x) t

structure ListAt (a : Desk F P) (p : Nat) (row : Bool) (φ : Role) (r : Nat)
    (x : Ctrl F P) : Prop where
  reg : 49≤r ∧ r≤52
  lo : 100≤x.index r
  slots : Block x.index (x.index r) (lanes a p row φ)
  stop : x.index (r+1)=x.index r+(lanes a p row φ).length

variable {φ : Role}
omit [Field F] [IntModule P] [DecidableLE P] in
theorem Bank.next (b : Bank a p row t x) (h : Hold x y) : Bank a p row t y := by
  obtain ⟨n,c,e⟩ := b.resident
  refine ⟨b.pool,⟨n,c,?_⟩,?_⟩
  · rw [h.slot (show 43≤root row by cases row <;> decide)
      (show root row≤60 by cases row <;> decide)]
    exact e.transport (fun _ l _=>h.above l)
  apply List.Pairwise.imp_of_mem _ b.sorted
  intro i j m s le
  rw [h.prices (high e m),h.prices (high e s)]
  exact le

omit [Field F] [IntModule P] [LE P] [DecidableLE P] in
theorem ListAt.next (c : ListAt a p row φ r x) (h : Hold x y) : ListAt a p row φ r y := by
  obtain ⟨lo,hi⟩ := c.reg
  have eq := h.slot (i:=r) (by omega) (by omega)
  refine ⟨c.reg,eq.symm ▸ c.lo,?_,?_⟩
  · rw [eq];exact c.slots.copy (fun _ l _=>h.above (Nat.le_trans c.lo l))
  rw [eq,h.slot (i:=r+1) (by omega) (by omega)]
  exact c.stop

#print axioms Bank.next
#print axioms ListAt.next
end PortZero
