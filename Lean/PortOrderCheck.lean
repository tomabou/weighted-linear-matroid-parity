import PortOrderEmit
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

structure Turn (x y : Ctrl F P) (xs : List Nat) : Prop extends Emit x y xs where
  read : ∀ i,63≤i → i≤68 → y.index i=x.index i

theorem Turn.id (h : 100≤x.index 73) : Turn x x [] :=
  ⟨Emit.id h,fun _ _ _=>rfl⟩

theorem Turn.scratch (t : Turn x y xs) (i : Nat) (l : 69≤i) (r : i≤70) (j : Nat) :
    Turn x (setI y i j) xs :=
  ⟨t.toEmit.set (by unfold spare;omega) (by omega) _,
    fun _ a b=>(set_ne _ _ (by omega)).trans (t.read _ a b)⟩

theorem Turn.join (h : Turn x y []) (t : Turn y z xs) : Turn x z xs :=
  ⟨h.toEmit.before t.toEmit,fun i a b=>(t.read i a b).trans (h.read i a b)⟩

def guardAt (i j : Nat) (c : Cmd) := equal i j c skip

def avoidAt (i j : Nat) (c : Cmd) := equal i j skip c

def pick := guardAt 67 69 (block pushOps)

def trial (l r : Nat) :=
  avoidAt 63 l (avoidAt 63 r (guardAt 68 70 pick))

def inspect (l r : Nat) :=
  block [.get 69 64,.get 70 65] ;;ₚ trial l r

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P} {D : Job F P} {a : Desk F P} {trees : Trees}

variable {Q : Prop} [Decidable Q] {cmd : Cmd}

def Tested (sc : Scalars P) (u : Input F P) (x : Ctrl F P) (cmd : Cmd) (n : Nat)
    (Q : Prop) [Decidable Q] :=
  ∃ y, Runs sc u cmd x y n ∧ Turn x y (if Q then [x.index 66] else [])

theorem Tested.yes (i j : Nat) (h : Tested sc u x cmd n Q) :
    Tested sc u x (guardAt i j cmd) (n+3) (x.index i=x.index j ∧ Q) := by
  obtain ⟨y,r,g⟩ := h
  by_cases e : x.index i=x.index j
  · exact ⟨y,(Runs.eq e r skip).mono (by omega),by simp only [e,true_and];exact g⟩
  exact ⟨x,(Runs.ne e (Runs.skip sc u x) cmd).mono (by omega),
    by simp only [e,false_and,↓reduceIte];exact Turn.id g.high⟩

theorem Tested.no (i j : Nat) (h : Tested sc u x cmd n Q) :
    Tested sc u x (avoidAt i j cmd) (n+3) (x.index i≠x.index j ∧ Q) := by
  obtain ⟨y,r,g⟩ := h
  by_cases e : x.index i=x.index j
  · exact ⟨x,(Runs.eq e (Runs.skip sc u x) cmd).mono (by omega),
      by simp only [e,ne_eq,not_true_eq_false,false_and,↓reduceIte];exact Turn.id g.high⟩
  exact ⟨y,Runs.ne e r skip,by simp [e];exact g⟩

theorem pickRun (sc : Scalars P) (u : Input F P) (lo : 100≤x.index 73) :
    Tested sc u x pick 5 (x.index 67=x.index 69) := by
  have h : Tested sc u x (block pushOps) 2 True :=
    ⟨_,straight sc u x pushOps,(push sc lo).1,(push sc lo).2⟩
  simpa only [and_true,pick] using h.yes 67 69

theorem inspectRun (sc : Scalars P) (u : Input F P) (l r : Nat)
    (a : l<69) (b : r<69) (safe : 100≤x.index 65) (lo : 100≤x.index 73) :
    Tested sc u x (inspect l r) 16 (x.index 63≠x.index l ∧ x.index 63≠x.index r ∧
      x.index 68=x.index (x.index 65) ∧ x.index 67=x.index (x.index 64)) := by
  let y := after sc x [.get 69 64,.get 70 65]
  have high : 100≤y.index 73 := lo
  have i : Turn x y [] := ((Turn.id lo).scratch 69 (by decide) (by decide) _).scratch
    70 (by decide) (by decide) _
  obtain ⟨w,run,p⟩ := (((pickRun sc u high).yes 68 70).no 63 r).no 63 l
  have L : y.index l=x.index l := (set_ne _ _ (by omega)).trans (set_ne _ _ (by omega))
  have R : y.index r=x.index r := (set_ne _ _ (by omega)).trans (set_ne _ _ (by omega))
  have n : y.index 70=x.index (x.index 65) := by
    change (setI x 69 (x.index (x.index 64))).index (x.index 65)=_
    exact set_ne _ _ (by omega)
  rw [L,R,n] at p
  exact ⟨w,(straight sc u x [.get 69 64,.get 70 65]).seq run,i.join p⟩

#print axioms inspectRun
end PortOrder
