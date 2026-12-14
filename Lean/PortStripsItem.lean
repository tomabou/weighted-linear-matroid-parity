import PortStripsLayout
import PortOrderBoard

/-! A single receiver inspection: read the actual role address from
the strip and emit the endpoint pointer iff the encoded role matches. -/
namespace PortStrips
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key read
open PortBill (physical)
open TensorBlocks (Table)
open StencilPort (header)
open ForestLine.Executable (Desk Shelf)
open PortRoster (Roster)
open PortScanArena (Arena Protected mark)
open PortLaunch.Records (ptr)
open PortRole (bank Words)
open PortClockShift (code)
open ParityGuard (Role)
open PeelArray (Block)
set_option maxHeartbeats 2100000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {F P : Type} {x y z : Ctrl F P} {t : Table} {u : Input F P}
  {R n i j k p q l m : Nat} {xs ys : List Nat} {r : Roster} {a : Desk F P}
open PortOrder (Emit spare pick pickRun)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {φ : Role} {ρ : Nat → Role}


def selected (ρ : Nat → Role) (φ : Role) (p : Nat) (xs : List Nat) :=
  (xs.filter fun i=>decide (ρ i=φ)).map (ptr p)

theorem limited (ρ : Nat → Role) (φ : Role) (p : Nat) (xs : List Nat) :
    (selected ρ φ p xs).length≤xs.length := by
  rw [selected,List.length_map]
  exact List.length_filter_le _ _

def one (ρ : Nat → Role) (φ : Role) (p i : Nat) :=
  if ρ i=φ then [ptr p i] else []

theorem selected_cons :
    selected ρ φ p (i::xs)=one ρ φ p i++selected ρ φ p xs := by
  by_cases test : ρ i=φ <;> simp [selected,one,test]

def readSteps : List Atom :=
  [.inc 63,.get 69 63,.get 69 69,.inc 63,.get 66 63,.inc 63]
def item := block readSteps ;;ₚ pick

theorem inspect (sc : Scalars P) (u : Input F P)
    (p₀ : 100≤x.index 63) (out : 100≤x.index 73)
    (prog : x.index 67=code φ)
    (tag : x.index (x.index 63+1)=j) (high : 100≤j)
    (role : x.index j=code (ρ i))
    (endpoint : x.index (x.index 63+2)=ptr p i) :
    ∃ y,Runs sc u item x y 11 ∧ Emit x y (one ρ φ p i) ∧ y.index 63=x.index 63+3 ∧
      y.index 64=x.index 64 ∧ y.index 67=x.index 67 := by
  let a := after sc x readSteps
  have ready : Emit x a [] := by
    unfold a readSteps
    simp only [after,act]
    repeat' apply Emit.set (ok:=by unfold spare;decide) (ne:=by decide)
    exact Emit.id out
  have amount : 100≤a.index 73 := out
  let b := setI x 63 (x.index 63+1)
  let c := setI b 69 (b.index (x.index 63+1))
  let d := setI c 69 (c.index (c.index 69))
  let e := setI d 63 (x.index 63+2)
  have value : a.index 69=code (ρ i) := by
    have ix : c.index 69=j := (set_ne x _ (show x.index 63+1≠63 by omega)).trans tag
    change c.index (c.index 69)=_
    rw [ix]
    exact (set_ne b _ (by omega)).trans ((set_ne x _ (by omega)).trans role)
  have cell : a.index 66=ptr p i := by
    change e.index (x.index 63+2)=_
    unfold e d c b
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega),set_ne _ _ (by omega),set_ne _ _ (by omega),endpoint]
  have want : a.index 67=code φ := prog
  obtain ⟨y,r,g⟩ := pickRun sc u amount
  simp only [want,value,cell,PortOrder.codeEq] at g
  exact ⟨y,(straight sc u x readSteps).seq r,ready.before g.toEmit,
    g.read 63 (by decide) (by decide),g.read 64 (by decide) (by decide),
    g.read 67 (by decide) (by decide)⟩

#print axioms inspect
end PortStrips
