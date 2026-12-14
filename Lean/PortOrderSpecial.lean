import PortOrderBoard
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


def go (r : Nat) (φ : Role) : List Word :=
  [.mov 64 48,.plus 64 r 1,.mov 66 23,.plus 66 r 2,.lit 67 (code φ)]
def special (r : Nat) (φ : Role) :=
  commands (go r φ) ;;ₚ block [.get 69 64] ;;ₚ pick

theorem oneBound (a : Desk F P) (p : Nat) (φ : Role) (i : Nat) :
    (one a p φ i).length≤1 := by unfold one;split <;> simp

variable {r : Nat}
theorem goRun (sc : Scalars P) (φ : Role) (h : Canvas t D R a x)
    (reg : 58≤r ∧ r≤61) (small : x.index r<span D.u) :
    ∃ y,Runs sc D.u (commands (go r φ)) x y (9*D.N+7) ∧ Emit x y [] ∧
      y.index 64=bank D.u.n R+x.index r ∧ y.index 66=ptr (base t D) (x.index r) ∧
      y.index 67=code φ := by
  have shape : r=58 ∨ r=59 ∨ r=60 ∨ r=61 := by omega
  have yes : (go r φ).all Word.okay := by rcases shape with rfl|rfl|rfl|rfl <;> rfl
  let y := endAt x (go r φ)
  have cost : price x (go r φ)=1+(x.index r*4+2+(1+(x.index r*5+2+(1+0)))) := by
    rcases shape with rfl|rfl|rfl|rfl <;> rfl
  have f : Emit x y [] := by
    simp only [y,go,endAt,Word.eval,jumped]
    repeat' apply Emit.set (ok:=by decide) (ne:=by decide)
    exact Emit.id h.here
  have q : y.index 64=x.index 48+x.index r*1 ∧ y.index 66=x.index 23+x.index r*2 := by
    rcases shape with rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩
  refine ⟨y,(commandsRun sc D.u x _ yes).mono ?_,f,?_,?_,rfl⟩
  · rw [cost];have := D.dim;omega
  · rw [q.1,h.data.role,Nat.mul_one]
  rw [q.2,h.data.pointer,ptr];omega

theorem specialRun (sc : Scalars P) (φ : Role) (h : Canvas t D R a x)
    (reg : 58≤r ∧ r≤61) (small : x.index r<span D.u)
    (available : x.index 73≤bank D.u.n R) :
    ∃ y,Runs sc D.u (special r φ) x y (9*D.N+13) ∧
      Emit x y (one a (base t D) φ (x.index r)) := by
  obtain ⟨w,b,e,hi,val,test⟩ := goRun sc φ h reg small
  let v := setI w 69 (w.index (w.index 64))
  have f : Emit x v [] := e.set (by decide) (by decide) _
  have x73 : x.index 73≤bank D.u.n R+x.index r := Nat.le_trans available (Nat.le_add_right ..)
  have read : v.index 69=code (a.s.g.role (x.index r)) := by
    change w.index (w.index 64)=_
    have := h.here
    rw [hi,e.same _ (by unfold spare;omega) (by rw [e.stop,List.length_nil];omega),
      h.sense _ small]
  obtain ⟨y,j,tested⟩ := pickRun sc D.u f.next
  have u : v.index 67=code φ := test
  have p : v.index 66=ptr (base t D) (x.index r) := val
  simp only [read,u,p,codeEq] at tested
  exact ⟨y,(b.seq ((straight sc D.u w [.get 69 64]).seq j)).mono
    (by change 9*D.N+7+(1+5)≤_;omega),f.before tested.toEmit⟩

#print axioms specialRun
end PortOrder
