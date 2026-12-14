import PortZeroProbe
import PeelArray

/-! A single pass through receiver pointers in the given order. Register
39 is the exclusive end; 40 the cursor; 41 the opposite bank root;
42 the current receiver. The sender result in 92 doubles as an early
termination flag. -/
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

structure Outer (x y : Ctrl F P) : Prop where
  keep : ∀ i, fixed i → i≠40 → i≠42 → y.index i=x.index i
  val : ∀ i, 10≤i → y.value i=x.value i
  mem : ∀ i, 3≤i → y.field i=x.field i
  res : y.result=x.result

theorem Outer.refl (x : Ctrl F P) : Outer x x :=
  ⟨fun _ _ _ _=>rfl,fun _ _=>rfl,fun _ _=>rfl,rfl⟩
theorem Outer.ofStable (s : Stable x y) : Outer x y :=
  ⟨fun _ l _ _=>s.keep _ l,s.val,s.mem,s.res⟩
theorem Outer.trans (h : Outer x y) (g : Outer y z) : Outer x z :=
  ⟨fun i a b c=>(g.keep i a b c).trans (h.keep i a b c),
    fun _ p=>(g.val _ p).trans (h.val _ p),fun _ p=>(g.mem _ p).trans (h.mem _ p),g.res.trans h.res⟩

theorem Outer.protectedAt (h : Outer x y) (hi : 128≤header tab) :
    Protected tab u R x y := by
  refine ⟨?_,h.mem,fun _ p _=>h.val _ (by omega),h.res⟩
  intro i l _ _
  exact h.keep i (by unfold fixed;omega) (by omega) (by omega)

theorem Outer.above (h : Outer x y) (hi : 100≤i) : y.index i=x.index i :=
  h.keep _ (by unfold fixed;omega) (by omega) (by omega)
theorem Outer.prices (h : Outer x y) (hi : 100≤i) : key y i=key x i := by
  unfold key;rw [h.val i (by omega),h.val (i+1) (by omega)]
theorem Outer.slot (h : Outer x y) (hi : 100≤i) : raw y i=raw x i :=
  h.above (show 100≤i+1 by omega)
theorem Outer.endEq (h : Outer x y) : y.index 39=x.index 39 :=
  h.keep 39 (by unfold fixed;decide) (by decide) (by decide)
theorem Outer.bank (h : Outer x y) (bank : Resident n b x.index t (x.index 41)) :
    Resident n b y.index t (y.index 41) := by
  rw [h.keep 41 (by unfold fixed;decide) (by decide) (by decide)]
  exact bank.transport (fun _ lo _=>h.above lo)

def more := block [.inc 40]
def halt := block [.mov 40 39]
def branch := block [.lit 90 0] ;;ₚ fork (.le 92 90) more halt

def step (tab : Table) (row : Bool) :=
  block [.get 42 40] ;;ₚ probe tab row ;;ₚ branch

def pass (tab : Table) (row : Bool) := loop (.le 39 40) (step tab row)

def pair (i j : Nat) : Option (Nat×Nat) := if i=0 then none else some (i,j)
def answer (x : Ctrl F P) := pair (x.index 92) (x.index 42)



variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}
variable [Std.IsLinearOrder P] [OrderedAdd P]

omit [Field F] [DecidableEq F] [DecidableLE P] [OrderedAdd P] [IntModule P] [Std.IsLinearOrder P] in
theorem Outer.sorted (h : Outer x y) (bank : Resident n b x.index t r)
    (ord : Ordered (key x) t) : Ordered (key y) t := by
  apply List.Pairwise.imp_of_mem _ ord
  intro i j a b e
  rw [h.prices (high bank a),h.prices (high bank b)];exact e

omit [OrderedAdd P] [Std.IsLinearOrder P] in
theorem switch (sc : Scalars P) (u : Input F P) (x : Ctrl F P) :
    ∃ y, Runs sc u branch x y 4 ∧ Outer x y ∧ y.index 92=x.index 92 ∧
      y.index 42=x.index 42 ∧
      y.index 40=(if x.index 92=0 then x.index 40+1 else x.index 39) := by
  let v := after sc x [.lit 90 0]
  have c := straight sc u x [.lit 90 0]
  have f : Outer x v := by
    refine ⟨?_,fun _ _=>rfl,fun _ _=>rfl,rfl⟩
    intro i h _ _
    exact set_ne _ _ (by unfold fixed at h;omega)
  by_cases h : x.index 92=0
  · have b : v.index 92≤v.index 90 := by change x.index 92≤0;omega
    have d := straight sc u v [.inc 40]
    refine ⟨_,(c.seq (Runs.yes (d:=.le 92 90) b d halt)).mono (by decide),
      f.trans ⟨?_,fun _ _=>rfl,fun _ _=>rfl,rfl⟩,rfl,rfl,?_⟩
    · intro i _ ne _
      exact set_ne _ _ ne
    simp only [h,↓reduceIte];rfl
  have b : ¬v.index 92≤v.index 90 := by change ¬x.index 92≤0;omega
  have d := straight sc u v [.mov 40 39]
  refine ⟨_,(c.seq (Runs.no (d:=.le 92 90) b d more)).mono (by decide),
    f.trans ⟨?_,fun _ _=>rfl,fun _ _=>rfl,rfl⟩,rfl,rfl,?_⟩
  · intro i _ ne _
    exact set_ne _ _ ne
  simp only [h,↓reduceIte];rfl

#print axioms switch
end PortZero
