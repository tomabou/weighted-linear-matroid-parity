import PortOrderCheck
/-! Domain for a four-rail pass. A shelf is in the actual two-pivot
order (not sorted-axis order); only its role function may have moved.
-/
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


instance (i : Nat) : Decidable (spare i) := by unfold spare;infer_instance

def firstReg (row : Bool) := if row then 60 else 58
def secondReg (row : Bool) := firstReg row+1
def left (D : Job F P) (row : Bool) :=
  if row then SinglePortStart.root D.u D.d.mate else trail D.u D.d.line
def right (D : Job F P) (row : Bool) :=
  if row then SinglePortStart.root D.u D.d.top else lead D.u D.d.line
def side (D : Job F P) (row : Bool) :=
  if row then (phase2 D.u D.d).N else (phase2 D.u D.d).B
def tag (row : Bool) := if row then 2 else 1

structure Canvas (t : Table) (D : Job F P) (R : Nat) (a : Desk F P) (x : Ctrl F P) : Prop where
  data : Slots t D R x
  low : 100≤extent t D.u
  below : extent t D.u+D.N≤R
  openAt : R≤x.index 73
  sense : ∀ i,i<span D.u → x.index (bank D.u.n R+i)=code (a.s.g.role i)
  lane : ∀ row i,i<span D.u → (tag row=x.index (extent t D.u+i) ↔ i∈side D row)

theorem Canvas.here (h : Canvas t D R a x) : 100≤x.index 73 :=
  Nat.le_trans h.low (Nat.le_trans (Nat.le_add_right ..) (Nat.le_trans h.below h.openAt))

theorem Canvas.during (h : Canvas t D R a x) (g : Emit x y xs)
    (endAt : y.index 73≤bank D.u.n R) : Canvas t D R a y := by
  have lo := h.low
  have b := h.below
  have c := h.openAt
  have d := h.data
  have keep (i) (k : spare i) (w : i<100) := g.low k w
  refine ⟨⟨(keep _ (by decide) (by decide)).trans d.dim,(keep _ (by decide) (by decide)).trans d.pointer,
    (keep _ (by decide) (by decide)).trans d.span,(keep _ (by decide) (by decide)).trans d.side,
    (keep _ (by decide) (by decide)).trans d.role,(keep _ (by decide) (by decide)).trans d.start,
    (keep _ (by decide) (by decide)).trans d.low,(keep _ (by decide) (by decide)).trans d.next,
    (keep _ (by decide) (by decide)).trans d.mate,(keep _ (by decide) (by decide)).trans d.tip⟩,
    lo,b,by rw [g.stop];omega,?_,?_⟩
  · intro i m
    have p : 100≤bank D.u.n R := by have := g.next;omega
    rw [g.same _ (by unfold spare;omega) (by omega),h.sense i m]
  intro r i m
  have := D.dim
  rw [g.same _ (by unfold spare;omega) (by omega)]
  exact h.lane r i m

theorem leftAt (h : Canvas t D R a x) (row : Bool) :
    x.index (firstReg row)=left D row := by
  cases row
  · exact h.data.low
  exact h.data.mate

theorem rightAt (h : Canvas t D R a x) (row : Bool) :
    x.index (secondReg row)=right D row := by
  cases row
  · exact h.data.next
  exact h.data.tip

theorem inRange (D : Job F P) (row : Bool) :
    left D row<span D.u ∧ right D row<span D.u := by
  have b := PortPivot.low_labels D.even D.offer.line
  have l := D.offer.row
  have m := D.offer.col
  cases row <;> simp [left,right,span,SinglePortStart.root] <;> omega

theorem codeEq (a b : Role) : code a=code b ↔ b=a := by
  cases a <;> cases b <;> decide

def one (a : Desk F P) (p : Nat) (φ : Role) (i : Nat) :=
  if a.s.g.role i=φ then [ptr p i] else []

def need (D : Job F P) (a : Desk F P) (row : Bool) (φ : Role) (i : Nat) : Prop :=
  i≠left D row ∧ i≠right D row ∧ i∈side D row ∧ a.s.g.role i=φ

instance (D : Job F P) (a : Desk F P) (row : Bool) (φ : Role) (i : Nat) :
    Decidable (need D a row φ i) := by unfold need;infer_instance

def rest (D : Job F P) (a : Desk F P) (p : Nat) (row : Bool) (φ : Role) (k : Nat) :=
  ((List.range k).filter (fun i=>decide (need D a row φ i))).map (ptr p)

theorem restBound (D : Job F P) (a : Desk F P) (p : Nat) (row : Bool) (φ : Role) (k : Nat) :
    (rest D a p row φ k).length≤k := by
  rw [rest,List.length_map]
  exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)

#print axioms Canvas.during
end PortOrder
