import PortZeroLookup
import PortScanProtected
import PortLaneRAMRead

/-! One receiver, one actual sparse read. The arithmetic on labels is
indirect addressing, not a unit-cost operation on arbitrary array offsets.
The low-word and caller-memory frame is explicit. -/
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

def fixed (i : Nat) : Prop :=
  i<7 ∨ i=9 ∨ 22≤i ∧ i<61 ∨ 63<i ∧ i<89 ∨ 94<i

structure Stable (x y : Ctrl F P) : Prop where
  keep : ∀ i, fixed i → y.index i=x.index i
  val : ∀ i, 10≤i → y.value i=x.value i
  mem : ∀ i, 3≤i → y.field i=x.field i
  res : y.result=x.result

theorem Stable.refl (x : Ctrl F P) : Stable x x := ⟨fun _ _=>rfl,fun _ _=>rfl,fun _ _=>rfl,rfl⟩
theorem Thin.stable (h : Thin x y) : Stable x y :=
  ⟨fun _ p=>h.keep _ (by unfold fixed at p;omega),h.val,fun _ _=>congrFun h.mem _,h.res⟩
theorem Stable.trans (h : Stable x y) (f : Stable y z) : Stable x z :=
  ⟨fun _ p=>(f.keep _ p).trans (h.keep _ p),fun _ p=>(f.val _ p).trans (h.val _ p),
   fun _ p=>(f.mem _ p).trans (h.mem _ p),f.res.trans h.res⟩

theorem Stable.protectedAt (h : Stable x y) (hi : 128≤header tab) :
    Protected tab u R x y :=
  ⟨fun i l _ _=>h.keep i (by unfold fixed;omega),h.mem,fun _ p _=>h.val _ (by omega),h.res⟩
theorem Stable.above (h : Stable x y) (hi : 100≤i) : y.index i=x.index i :=
  h.keep _ (by unfold fixed;omega)
theorem Stable.prices (h : Stable x y) (hi : 100≤i) : key y i=key x i := by
  unfold key;rw [h.val i (by omega),h.val (i+1) (by omega)]

def raw (x : Ctrl F P) (p : Nat) := x.index (p+1)

def load (row : Bool) : List Atom :=
  [.mov 20 (if row then 92 else 42),.inc 20,.get 20 20,
   .mov 21 (if row then 42 else 92),.inc 21,.get 21 21]

def fetch (tab : Table) (row : Bool) := block (load row) ;;ₚ
  PortLaneRAMRead.embed (StencilRawRead.cmd tab)

def valAt (A : Nat→Nat→F) (row : Bool) (i j : Nat) := if row then A i j else A j i

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

omit [DecidableEq F] [DecidableLE P] in
theorem pulled (row : Bool) (lo : 100≤x.index 92) (hi : 100≤x.index 42) :
    let y := after sc x (load row)
    y.index 20=(if row then raw x (x.index 92) else raw x (x.index 42)) ∧
    y.index 21=(if row then raw x (x.index 42) else raw x (x.index 92)) ∧
    ∀ i, i≠20 → i≠21 → y.index i=x.index i := by
  have x20 : x.index 92+1≠20 := by omega
  have x21 : x.index 92+1≠21 := by omega
  have y20 : x.index 42+1≠20 := by omega
  have y21 : x.index 42+1≠21 := by omega
  cases row <;> simp [load,after,act,setI,put,raw,x20,x21,y20,y21] <;>
    intro i h1 h2 <;> simp [h1,h2]

theorem rawRun (row : Bool) (head : 128≤header tab) (ok : Arena tab u R x)
    (data : Buffer tab s (physical u.n) (width u.n) (directory tab u.n) (tape x))
    (room : physical u.n≤64*width u.n*width u.n)
    (lo : 100≤x.index 92) (hi : 100≤x.index 42)
    (a : raw x (x.index 92)<physical u.n) (b : raw x (x.index 42)<physical u.n) :
    ∃ y, Runs sc u (fetch tab row) x y (6+StencilRawRead.cost tab (width u.n)) ∧
      Stable x y ∧ y.index 92=x.index 92 ∧
      y.field 1=valAt (eval s) row (raw x (x.index 92)) (raw x (x.index 42)) := by
  let z := after sc x (load row)
  obtain ⟨az,bz,same⟩ := pulled (sc:=sc) row lo hi
  have safe : Stable x z :=
    ⟨fun i p=>same _ (by unfold fixed at p;omega) (by unfold fixed at p;omega),
     fun _ _=>rfl,fun _ _=>rfl,rfl⟩
  have installed := (safe.protectedAt head).buffer ok data
  have left : (tape z).ix 20<physical u.n := by
    change z.index 20<_
    rw [az];split <;> assumption
  have right : (tape z).ix 21<physical u.n := by
    change z.index 21<_
    rw [bz];split <;> assumption
  obtain ⟨y,r,p,_,_⟩ := StencilRawRead.run installed.directory installed.live room left right
  let v := RollCode.pack z y z.pc
  have afterRead : Stable z v :=
    ⟨fun i h=>p.fixed _ (by unfold fixed at h;omega),fun _ _=>rfl,p.stable,rfl⟩
  refine ⟨v,(straight sc u x (load row)).seq (PortLaneRAMRead.lift (x:=z) r),
    safe.trans afterRead,(p.fixed _ (by decide)).trans (same 92 (by decide) (by decide)),?_⟩
  change y.mem 1=_
  rw [p.read]
  change eval s (z.index 20) (z.index 21)=_
  rw [az,bz]
  cases row <;> rfl

#print axioms rawRun
end PortZero
