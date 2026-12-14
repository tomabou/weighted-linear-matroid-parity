import PortOwnerReset
import BoardArms
/-! Arbitrary signed release itinerary reversal as a physical linear loop. The paired walk is reversed word-by-word, so each pair is swapped exactly as required. -/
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

open BoardWalk (Legs Route)
open PeelArray (Block)
variable {xs : Legs} {xs₀ : List Nat}

def data (xs : Legs) : List Nat := xs.flatMap fun ij=>[ij.1,ij.2]
theorem length (xs : Legs) : (data xs).length=2*xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    unfold data at ih ⊢
    simp [ih,Nat.mul_add,Nat.add_comm];omega

theorem flipped (xs : Legs) : data (Route.flipped xs)=(data xs).reverse := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    unfold data Route.flipped at ih ⊢
    simp only [List.reverse_cons,List.map_append,List.map_singleton,List.flatMap_append,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,List.reverse_append,ih]
    rfl

def copy := block [.get 37 30,.dec 40,.save 40 37,.inc 30]
def walk := loop (.le 31 30) copy

structure Reversed (x y : Ctrl F P) (U : Nat) (xs : List Nat) : Prop where
  base : y.index 40=U
  block : Block y.index U xs.reverse
  keep : ∀i,i≠30→i≠37→i≠40→i<U ∨ U+xs.length≤i→y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem walkRun (sc : Scalars P) (u : Input F P) (list : Block x.index S xs₀)
    (src : x.index 30=S) (endAt : x.index 31=S+xs₀.length)
    (out : x.index 40=T+xs₀.length) (lo : 49≤S) (sep : S+xs₀.length≤T) :
    ∃y,Runs sc u walk x y (6*xs₀.length+1) ∧ Reversed x y T xs₀ := by
  induction xs₀ generalizing x S with
  | nil =>
    have t : test x (.le 31 30) := by rw [test,src,endAt];simp
    exact ⟨x,Runs.stop sc u t _,out,trivial,fun _ _ _ _ _=>rfl,rfl,rfl,rfl⟩
  | cons a xs ih =>
    rw [List.length_cons] at endAt out sep
    have e : ¬test x (.le 31 30) := by rw [test,src,endAt];omega
    let U:=T+xs.length
    let z:=setI (setI (setI (setI x 37 a) 40 U) U a) 30 (S+1)
    have r : Runs sc u copy x z 4 := by
      have h : after sc x [.get 37 30,.dec 40,.save 40 37,.inc 30]=z := by
        simp [after,act,setI,put,z,src,list.1,out,U,show 30≠T+xs.length by omega]
      rw [←h];exact straight sc u x _
    have keep (i : Nat) (v : i≠30 ∧ i≠37 ∧ i≠40 ∧ i≠U) : z.index i=x.index i := by
      unfold z
      repeat rw [set_ne _ _ (by omega)]
    obtain ⟨y,p,b⟩:=ih (x:=z) (S:=S+1)
      (PeelArray.Block.copy list.2 (fun i l h=>keep i (by unfold U;omega))) rfl
      (by rw [keep _ (by unfold U;omega),endAt];omega)
      (by unfold z;rw [set_ne _ _ (by decide),set_ne _ _ (by unfold U;omega),set_eq])
      (by omega) (by omega)
    refine ⟨y,(Runs.again e r p).mono (by rw [List.length_cons];omega),b.base,?_,?_,
      b.field,b.val,b.res⟩
    · rw [List.reverse_cons]
      apply b.block.join
      rw [List.length_reverse]
      refine ⟨?_,trivial⟩
      rw [b.keep _ (by omega) (by omega) (by omega) (by omega)]
      change z.index U=a
      unfold z
      rw [set_ne _ _ (by unfold U;omega),set_eq]
    intro i a₀ a₁ a₂ s
    rw [List.length_cons] at s
    exact (b.keep i a₀ a₁ a₂ (by omega)).trans (keep i (by unfold U;omega))

#print axioms walkRun
end Arm

end PortOwnerView

