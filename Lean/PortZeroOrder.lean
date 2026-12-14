import PortZeroDesk

/-! The exact priority order: meetings before discoveries, rows before
columns within a role, then the input desk's own shelf order. -/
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

def links (a b : Outcome) : Outcome := match a with | some x => some x | none => b

theorem firstAppend (f : Nat→Outcome) (l r : List Nat) :
    first f (l++r)=links (first f l) (first f r) := by
  induction l with
  | nil => rfl
  | cons i xs ih =>
    rw [List.cons_append,first,first]
    cases f i
    · exact ih
    rfl

def audience (a : Desk F P) (row : Bool) (role : Role) :=
  (if row then a.shelf.cols else a.shelf.rows).filter fun j=>decide (a.s.g.role j=role)

def lanes (a : Desk F P) (p : Nat) (row : Bool) (role : Role) :=
  (audience a row role).map (ptr p)

theorem audienceMem {role : Role} (m : j∈audience a row role) :
    j∈a.shelf.axes ∧ Side a (!row) j := by
  have h := (List.mem_filter.mp m).1
  cases row
  · exact ⟨List.mem_append_left _ h,h⟩
  exact ⟨List.mem_append_right _ h,h⟩

theorem audienceEq (a : Desk F P) (role : Role) :
    audience a false role ++ audience a true role=a.domain role := by
  change a.shelf.rows.filter _ ++ a.shelf.cols.filter _ =
    (a.shelf.rows ++ a.shelf.cols).filter _
  rw [List.filter_append]

variable [Field F] [DecidableEq F] [IntModule P] [DecidableEq P]

def offer (a : Desk F P) (p : Nat) (j : Nat) := expected a p (PortScanLift.raw p j)

def post (a : Desk F P) := links a.meet a.discover

theorem matchFirst (a : Desk F P) (p : Nat) (xs : List Nat) :
    first (offer a p) (xs.map (ptr p)) =
      ((xs.filterMap a.pick).find? a.test).map (PortScanLift.edge p) := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    rw [List.map_cons,first,List.filterMap_cons]
    have r : offer a p (ptr p j)=expected a p j := by
      unfold offer;rw [PortScanLift.name]
    rw [r]
    cases e : a.sender j with
    | none => simpa [expected,Desk.pick,e] using ih
    | some i =>
      by_cases eq : a.s.g.block i=a.s.g.block j
      · simpa [expected,Desk.pick,e,eq] using ih
      cases test : a.test (i,j)
      · simpa [expected,Desk.pick,e,eq,test] using ih
      simp [expected,Desk.pick,e,eq,test,PortScanLift.edge]

theorem byRole (a : Desk F P) (p : Nat) (role : Role) :
    links (first (offer a p) (lanes a p false role))
      (first (offer a p) (lanes a p true role)) =
      (a.probe role).map (PortScanLift.edge p) := by
  rw [←firstAppend,lanes,lanes,←List.map_append,audienceEq,matchFirst]
  rfl

theorem priority (a : Desk F P) (p : Nat) :
    links (first (offer a p) (lanes a p false .plus))
      (links (first (offer a p) (lanes a p true .plus))
        (links (first (offer a p) (lanes a p false .idle))
          (first (offer a p) (lanes a p true .idle)))) =
      (post a).map (PortScanLift.edge p) := by
  have assoc (x y z : Outcome) : links x (links y z)=links (links x y) z := by
    cases x <;> rfl
  rw [assoc,byRole,byRole]
  change links (a.meet.map _) (a.discover.map _)=(links a.meet a.discover).map _
  cases a.meet <;> rfl

#print axioms priority
end PortZero
