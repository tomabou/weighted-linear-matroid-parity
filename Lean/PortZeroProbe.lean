import PortZeroContact

/-! The candidate answerAt does not depend on a matrix oracle. One compiled
branch first asks the price tree, then (only if necessary) the actual store. -/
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

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}
variable [Std.IsLinearOrder P] [OrderedAdd P]

def probe (tab : Table) (row : Bool) :=
  lookup ;;ₚ fork (.le 92 90) skip (checked tab row)

def answerAt (s : Store F) (x : Ctrl F P) (row : Bool) (p j : Nat) :=
  if p=0 then 0 else allow s x row p j

def salary (tab : Table) (n : Nat) (t : Tree Nat Nat) :=
  25*depth t + 26 + StencilRawRead.cost tab (width n)

theorem point (row : Bool) (head : 128≤header tab) (ok : Arena tab u R x)
    (data : Buffer tab s (physical u.n) (width u.n) (directory tab u.n) (tape x))
    (room : physical u.n≤64*width u.n*width u.n)
    (bank : Resident n b x.index t (x.index 41))
    (input : 100≤x.index 42) (sorted : Ordered (key x) t)
    (a : ∀ i ∈ items t, raw x i<physical u.n) (c : raw x (x.index 42)<physical u.n) :
    ∃ y, Runs sc u (probe tab row) x y (salary tab u.n t) ∧ Stable x y ∧
      ∃ p, Exact (key x) (-key x (x.index 42)) t p ∧
        y.index 92=answerAt s x row p (x.index 42) := by
  obtain ⟨v,r,f,e,z⟩ := matchHeight (sc:=sc) (u:=u) bank input sorted
  by_cases h : v.index 92 = 0
  · have test : v.index 92 ≤ v.index 90 := by omega
    refine ⟨v,(r.seq (Runs.yes (d:=.le 92 90) test (Runs.skip sc u v)
      (checked tab row))).mono ?_,f.stable,v.index 92,e,?_⟩
    · unfold salary;omega
    simp only [answerAt,h,↓reduceIte]
  have nz : ¬v.index 92 ≤ v.index 90 := by omega
  have hit := e.resolve_left (fun a=>h a.1)
  have g := f.stable
  have m := g.keep 42 (by unfold fixed;decide)
  have a' : raw v (v.index 92)<physical u.n := by
    unfold raw
    rw [g.above (show 100≤v.index 92+1 by have := hit.1;omega)]
    exact a _ hit.2.1
  have c' : raw v (v.index 42)<physical u.n := by
    unfold raw
    rw [m,g.above (show 100≤x.index 42+1 by omega)]
    exact c
  have protect := g.protectedAt (u:=u) (R:=R) head
  obtain ⟨y,q,l,w⟩ := direct (sc:=sc) row head (protect.arena ok) (protect.buffer ok data)
    room hit.1 (by rwa [m]) a' c'
  refine ⟨y,(r.seq (Runs.no (d:=.le 92 90) nz q skip)).mono ?_,g.trans l,v.index 92,e,?_⟩
  · unfold salary;omega
  rw [w,m,lookupAllow row f hit.1 input]
  simp only [answerAt,h,↓reduceIte]

#print axioms point
end PortZero
