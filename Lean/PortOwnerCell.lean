import PortOwnerProgram
/-! One transparent push/pop micro-operation. The only reads are the parent membership bit, the old current crown and a row entry. No lookup of a buried child is made. -/
namespace PortOwnerView
open Lean.Grind ParityCode ParityPrice ParityMachine
open ForestLine.Executable (Book Desk Frontline Shelf)
open PortChart.Exit (Books Network)
open PortBill (physical)
open TensorBlocks (Table)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {R N k i j l : Nat}
  {a d a₁ d₁ : Desk F P} {ms ds ms₁ ds₁ : Nat→Option Nat} {x y : Ctrl F P}
  {w v : Books P}


open PortChart hiding physical
open PortChart.Replay (hop hopRun jumped Untouched)
open PortGauge.Trim.Yard (runUp runUpRun vault)
open PortGauge.Trim.Yard.Files (rootCell)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortScanArena (Arena)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {z : Ctrl F P} {V H D C S M A B E L T n r : Nat}

namespace Machine

def writePair (add inside touched : Bool) :=
  block [.save 30 (if add then (if inside then 38 else 35) else 39),
    .save 31 (if touched then (if add then 34 else 39) else 38)]

def choose (add : Bool) := fork (.le 37 35)
  (equal 33 34 (writePair add false true) (writePair add false false))
  (writePair add true true)
def localStep (add : Bool) := (block [.get 37 32,.get 38 31,.get 39 30] ;;ₚ choose add) ;;ₚ
  block [.inc 30,.inc 31,.inc 32,.inc 33]
def cursor (add : Bool) := loop (.le 36 33) (localStep add)
def nextRow (add : Bool) (bit old now : Nat) :=
  if add then (if bit=0 then 0 else now) else old
def nextCrown (add : Bool) (bit old now i donor : Nat) :=
  if bit=0 ∧ i≠donor then now else (if add then donor else old)
def setPair (x : Ctrl F P) (a b p q : Nat) := setI (setI x a p) b q

variable {add : Bool}
theorem chooseRun (sc : Scalars P) (u : Input F P) (add : Bool)
    (l : 49≤x.index 30) (z : x.index 35=0) :
    Runs sc u (choose add) x
      (setPair x (x.index 30) (x.index 31)
        (nextRow add (x.index 37) (x.index 39) (x.index 38))
        (nextCrown add (x.index 37) (x.index 39) (x.index 38) (x.index 33) (x.index 34))) 6 := by
  have literal (a b : Nat) (small : b<49) :
      Runs sc u (block [.save 30 a,.save 31 b]) x
        (setPair x (x.index 30) (x.index 31) (x.index a) (x.index b)) 2 := by
    have e : after sc x [.save 30 a,.save 31 b]=
        setPair x (x.index 30) (x.index 31) (x.index a) (x.index b) := by
      simp [after,act,setI,put,setPair,show 31≠x.index 30 by omega,show b≠x.index 30 by omega]
    rw [←e]
    exact straight sc u x _
  by_cases off : x.index 37=0
  · have test₀ : test x (.le 37 35):=by rw [test,z,off];omega
    by_cases same : x.index 33=x.index 34
    · have q:=literal (if add then 35 else 39) (if add then 34 else 39) (by split <;>decide)
      have a:=Runs.yes test₀ (Runs.eq same q (writePair add false false)) (writePair add true true)
      cases add <;> simp only [choose,writePair,nextRow,nextCrown,off,same,z,↓reduceIte,
        ne_eq,not_true_eq_false,and_false,Bool.false_eq_true] at a ⊢ <;> exact a.mono (by decide)
    have q:=literal (if add then 35 else 39) 38 (by decide)
    have a:=Runs.yes test₀ (Runs.ne same q (writePair add false true)) (writePair add true true)
    cases add <;> simp [choose,writePair,nextRow,nextCrown,off,same,z] at a ⊢ <;> exact a
  have test₀ : ¬test x (.le 37 35):=by rw [test,z];omega
  have q:=literal (if add then 38 else 39) (if add then 34 else 39) (by split <;>decide)
  have a:=Runs.no test₀ q (equal 33 34 (writePair add false true) (writePair add false false))
  cases add <;> simp [choose,writePair,nextRow,nextCrown,off] at a ⊢ <;> exact a.mono (by decide)

#print axioms chooseRun
end Machine

end PortOwnerView

