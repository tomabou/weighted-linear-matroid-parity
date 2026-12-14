import PortOwnerCycle
/-! The predecessor pass denotes a pointwise reroute exactly on represented live senders. No previous dormant logical word is assumed equal to its alias tape. -/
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

namespace Arm

open BoardWalk (Legs)
open PeelArray (Block)
open PortArm (slot owner pointer Directory)
open PortArm.Donor (bank Tagged)
open ParityGuard (Role)
variable {xs : Legs} {g d₀ y₀ t₀ m o U J K Q W Y : Nat}

namespace Redirect

variable {owner₀ : Nat→Nat} {old : Nat→Option Nat}

noncomputable def routed (x : Ctrl F P) (T U A N D p : Nat) (prev : Nat→Option Nat)
    (k : Nat) : Option Nat := by
  classical
  exact if Reach x T U A 0 N (owner T N k+1) then (prev k).map (Book.reroute D p) else prev k

theorem routedAt {p : Nat} (dir : PortArm.Slots T N x owner₀)
    (j : Nat) (hj : j<N) (on : lit x (A+j) (U+j)) :
    routed x T U A N D p old (owner₀ j)=(old (owner₀ j)).map (Book.reroute D p):=by
  rw [routed,ite_eq_left]
  exact ⟨j,Nat.zero_le _,by omega,on,by rw [dir.addr _ hj]⟩

theorem fixedOff {p : Nat} (dir : PortArm.Slots T N x owner₀) (i : Nat)
    (quiet : ∀j,j<N→owner₀ j=i→¬ lit x (A+j) (U+j)) :
    routed x T U A N D p old i=old i:=by
  rw [routed,ite_eq_right]
  rintro ⟨j,h,hj,on,at₁⟩
  rw [dir.addr j (by omega),owner,owner] at at₁
  exact quiet _ (by omega) (by omega) on

theorem rotWord (T D p : Nat) (a : Option Nat) (lo:49≤T) :
    rot (slot T D) (slot T p) (pointer T a)=pointer T (a.map (Book.reroute D p)):=by
  cases a with
  | none=>simp [pointer,rot,slot,show 0≠T+2*D by omega]
  | some a=>
    simp only [pointer,Option.map_some,Book.reroute,rot,slot]
    by_cases e:a=D
    · subst a;simp
    simp [e,show 2*a≠2*D by omega]

theorem Applied.keep (h : Applied x y T U A S D 0 N)
    (dir : PortArm.Slots T N x owner₀) (l : Nat) (hl : safe l)
    (off : ∀i,i<N→l≠owner T N i+1) : y.index l=x.index l :=by
  apply h.no _ hl
  rintro ⟨j,m,n,_,c⟩
  rw [dir.addr j (by omega)] at c
  exact off _ (dir.bounded j (by omega)) c.symm

theorem Applied.translated {p : Nat} (h : Applied x y T U A (slot T D) (slot T p) 0 N)
    (lo : 49≤T)
    (mark : ∀k,k<N→x.index (owner T N k+1)=pointer T (old k))
    (k : Nat) (m : k<N):
    y.index (owner T N k+1)=pointer T (routed x T U A N D p old k):=by
  rw [routed]
  split
  next on =>
    rw [h.yes _ (by unfold owner;omega) on,mark _ m,rotWord _ _ _ _ lo]
  next off =>
    rw [h.no _ (by unfold safe owner;omega) off,mark _ m]

theorem Applied.directory {p : Nat} (h : Applied x y T U A (slot T D) (slot T p) 0 N)
    (dir : Directory T N x d.s) (lo : 49≤T) :
    Directory T N y {d.s with prev:=routed x T U A N D p d.s.prev}:=by
  refine ⟨⟨dir.slots.bounded,?_,?_⟩,⟨h.translated lo dir.links.prev,?_,?_⟩⟩
  · intro i hi
    exact (h.keep dir.slots _ (by unfold safe slot;omega) (fun j hj=>by unfold owner slot;omega)).trans
      (dir.slots.addr _ hi)
  · intro i hi
    exact (h.keep dir.slots _ (by unfold safe slot;omega) (fun j hj=>by unfold owner slot;omega)).trans
      (dir.slots.name _ hi)
  · intro i hi
    exact (h.keep dir.slots _ (by unfold safe owner;omega) (fun j hj=>by unfold owner;omega)).trans
      (dir.links.gate _ hi)
  intro i hi
  exact (h.keep dir.slots _ (by unfold safe owner;omega) (fun j hj=>by unfold owner;omega)).trans
    (dir.links.name _ hi)

#print axioms Applied.directory
#print axioms routedAt
#print axioms fixedOff

end Redirect

end Arm

end PortOwnerView

