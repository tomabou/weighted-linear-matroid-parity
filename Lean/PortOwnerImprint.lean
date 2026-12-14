import PortOwnerStroke
/-! Header write barrier. A found entry writes both fields directly; an absent entry writes neither. The old unbounded dormant values are not arguments to the procedure. -/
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

variable {found : Option (Nat×Nat)}

def earlier (found : Option (Nat×Nat)) (T old : Nat) :=
  found.elim old (fun a=>slot T a.1)
def inlet (found : Option (Nat×Nat)) (old : Nat) :=
  found.elim old Prod.snd

def imprintBody:=runUp 29 10 25 2 ;;ₚ
  block [.mov 36 19,.inc 36,.save 36 29,.inc 36,.save 36 26]
def imprint:= equal 28 16 (block []) imprintBody

structure Imprinted (x y : Ctrl F P) (T o : Nat) (found : Option (Nat×Nat)) : Prop where
  link : y.index (o+1)=earlier found T (x.index (o+1))
  gate : y.index (o+2)=inlet found (x.index (o+2))
  keep : ∀i,i≠11→i≠29→i≠36→i≠o+1→i≠o+2→y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem imprintRun (sc : Scalars P) (u : Input F P)
    (result : outcome x found) (base : x.index 10=T) (pos : x.index 19=o)
    (low : 49≤o) (zero : x.index 16=0)
    (small : ∀a b,found=some (a,b)→a<N) :
    ∃y,Runs sc u imprint x y (5*N+11) ∧ Imprinted x y T o found:=by
  cases found with
  | none =>
    have e : x.index 28=x.index 16 := (show x.index 28=0 from result).trans zero.symm
    exact ⟨x,(Runs.eq e (show Runs sc u (block []) x x 0 from straight sc u x _) _).mono
      (by omega),rfl,rfl,fun _ _ _ _ _ _=>rfl,rfl,rfl,rfl⟩
  | some a =>
    obtain ⟨a,b⟩:=a
    obtain ⟨yes,pa,ga⟩:=result
    have ne : x.index 28≠x.index 16:=by omega
    have lt:=small a b rfl
    obtain ⟨z,p,h⟩:=runUpRun sc u x 29 10 25 2 (by decide)
      (by unfold PortGauge.Trim.Yard.guard;decide) (by decide) (by decide)
    rw [base,pa] at h
    rw [pa] at p
    have v1 : z.index 29=slot T a:=by rw [h.out,slot];omega
    have v2 : z.index 19=o:=(h.kept 19 (by decide) (by decide)).trans pos
    have v3 : z.index 26=b:=(h.kept 26 (by decide) (by decide)).trans ga
    let y:=setI (setI (setI (setI (setI z 36 o) 36 (o+1)) (o+1) (slot T a))
      36 (o+2)) (o+2) b
    have q : Runs sc u (block [.mov 36 19,.inc 36,.save 36 29,.inc 36,.save 36 26]) z y 5:=by
      have l : after sc z [.mov 36 19,.inc 36,.save 36 29,.inc 36,.save 36 26]=y:=by
        simp [after,act,setI,put,y,v1,v2,v3,show 36≠o+1 by omega,show 26≠o+1 by omega]
      rw [←l];exact straight sc u z _
    refine ⟨y,(Runs.ne ne (p.seq q) _).mono (by omega),?_,?_,?_,h.field,h.val,h.res⟩
    · unfold y;rw [set_ne _ _ (by omega),set_ne _ _ (by omega),set_eq];rfl
    · exact set_eq _ _ _
    intro i h1 h2 h3 h4 h5
    unfold y
    repeat rw [set_ne _ _ (by omega)]
    exact h.kept i h1 h2

theorem probeSmall (xs : Legs) (base : r<N) (size : ∀a b,(a,b)∈xs→b<N) :
    ∀a b,probe d₀ r xs=some (a,b)→a<N := by
  induction xs generalizing r with
  | nil=>intro a b e;contradiction
  | cons p xs ih=>
    obtain ⟨x,y⟩:=p
    intro a b hit
    rw [probe] at hit
    split at hit
    · exact ((Prod.mk.inj (Option.some.inj hit)).1) ▸ base
    exact ih (size _ _ List.mem_cons_self) (fun _ _ m=>size _ _ (List.mem_cons_of_mem _ m)) _ _ hit

#print axioms imprintRun

end Arm

end PortOwnerView

