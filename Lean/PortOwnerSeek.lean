import PortOwnerForm
/-! Literal scan of the itinerary, with parent and input registers set before a successful activation. No matrix entry, dormant owner header, or prior tag is read. -/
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

def sameLeg : Form := .either (.atom 26 24) (.atom 36 24)

def seekStep := block [.get 26 29,.inc 29,.get 36 29,.inc 29] ;;ₚ
  sameLeg.branch (block [.lit 28 1,.mov 29 31]) (block [.mov 25 36])

def seekLoop:=loop (.le 31 29) seekStep
def seek:=block [.mov 25 32,.lit 28 0,.mov 29 30] ;;ₚ seekLoop

def outcome (x : Ctrl F P) : Option (Nat×Nat)→Prop
 | none=>x.index 28=0
 | some (a,b)=>x.index 28=1 ∧ x.index 25=a ∧ x.index 26=b

structure Sought (x y : Ctrl F P) (e : Option (Nat×Nat)) : Prop where
  result : outcome y e
  keep : ∀i,i<25 ∨ 29<i ∧ i≠36 → y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem seekLoopRun (sc : Scalars P) (u : Input F P) (xs : Legs)
    (stem : x.index 24=d₀) (base : x.index 25=r) (off : x.index 28=0)
    (pos : x.index 29=S) (endAt : x.index 31=S+2*xs.length)
    (src : Block x.index S (data xs)) (low : 49≤S) :
    ∃y,Runs sc u seekLoop x y (14*xs.length+1) ∧ Sought x y (probe d₀ r xs) := by
  induction xs generalizing x S r with
  | nil =>
    have t : test x (.le 31 29) := by rw [test,endAt,pos];simp
    exact ⟨x,Runs.stop sc u t _,off,fun _ _=>rfl,rfl,rfl,rfl⟩
  | cons h xs ih =>
    obtain ⟨a,b⟩:=h
    rw [List.length_cons] at endAt
    have t : ¬test x (.le 31 29) := by rw [test,endAt,pos];omega
    let z:=setI (setI (setI (setI x 26 a) 29 (S+1)) 36 b) 29 (S+2)
    have q : Runs sc u (block [.get 26 29,.inc 29,.get 36 29,.inc 29]) x z 4 := by
      have h : after sc x [.get 26 29,.inc 29,.get 36 29,.inc 29]=z := by
        simp [after,act,setI,put,z,pos,src.1,src.2.1,show S+1≠26 by omega,
          show S+1≠29 by omega]
      rw [←h];exact straight sc u x _
    have hold (i : Nat) (v : i≠26 ∧ i≠29 ∧ i≠36) : z.index i=x.index i:=by
      unfold z
      repeat rw [set_ne _ _ (by omega)]
    have ch : z.index 26=a:=by simp [z,setI,put]
    have b₁ : z.index 36=b:=by simp [z,setI,put]
    have hit : Form.ok z sameLeg=true ↔ a=d₀ ∨ b=d₀ := by
      simp only [sameLeg,Form.ok,Bool.or_eq_true,decide_eq_true_eq,ch,b₁,hold _ (by decide : 24≠26 ∧ 24≠29 ∧ 24≠36),stem]
    rw [probe]
    by_cases yes : a=d₀ ∨ b=d₀
    · rw [ite_eq_left yes]
      let v:=setI (setI z 28 1) 29 (z.index 31)
      have s : Runs sc u (block [.lit 28 1,.mov 29 31]) z v 2:=straight sc u z _
      have head : Runs sc u seekStep x v 12 :=
        q.seq (Form.take (hit.mpr yes) s _)
      have done : test v (.le 31 29):=by simp [test,v,setI,put]
      refine ⟨v,(Runs.again t head (Runs.stop sc u done _)).mono (by simp;omega),?_,?_,rfl,rfl,rfl⟩
      · change v.index 28=1 ∧ v.index 25=r ∧ v.index 26=a
        simp [v,setI,put,ch,hold _ (by decide : 25≠26 ∧ 25≠29 ∧ 25≠36),base]
      intro i l
      unfold v
      rw [set_ne _ _ (by omega),set_ne _ _ (by omega),hold _ (by omega)]
    rw [ite_eq_right yes]
    let v:=setI z 25 (z.index 36)
    have s : Runs sc u (block [.mov 25 36]) z v 1:=straight sc u z _
    have head : Runs sc u seekStep x v 11 :=
      q.seq (Form.leave (mt hit.mp yes) s _)
    have stay (i : Nat) (u : i≠25 ∧ i≠26 ∧ i≠29 ∧ i≠36) : v.index i=x.index i:=
      (set_ne _ _ u.1).trans (hold _ u.2)
    obtain ⟨y,p,keep⟩:=ih (x:=v) (S:=S+2) (r:=b) ((stay _ (by decide)).trans stem)
      ((set_eq _ _ _).trans b₁) ((stay _ (by decide)).trans off)
      (by unfold v z;rw [set_ne _ _ (by decide),set_eq])
      (by rw [stay _ (by decide),endAt];omega)
      (src.2.2.copy (fun i m _=>stay _ (by omega))) (by omega)
    exact ⟨y,(Runs.again t head p).mono (by simp;omega),keep.result,
      fun i n=>(keep.keep _ n).trans (stay _ (by omega)),keep.field,keep.val,keep.res⟩

theorem seekRun (sc : Scalars P) (u : Input F P) (a : Stated x S r g t₀ y₀ xs)
    (stem : x.index 24=d₀) (low : 49≤S) :
    ∃y,Runs sc u seek x y (14*xs.length+4) ∧ Sought x y (probe d₀ r xs) := by
  let w:=setI (setI (setI x 25 (x.index 32)) 28 0) 29 (x.index 30)
  have h : Runs sc u (block [.mov 25 32,.lit 28 0,.mov 29 30]) x w 3:=straight sc u x _
  have k (i : Nat) (hi : i<25 ∨ 29<i) : w.index i=x.index i:=by
    unfold w;repeat rw [set_ne _ _ (by omega)]
  obtain ⟨y,c,l⟩:=seekLoopRun sc u xs (x:=w) (r:=r) (S:=S) ((k _ (by decide)).trans stem)
    (by simp [w,setI,put,a.stem]) rfl (by simp [w,setI,put,a.left])
    (by rw [k _ (by decide),a.right,length]) (a.source.copy (fun i b _=>k _ (by omega))) low
  exact ⟨y,(h.seq c).mono (by omega),l.result,fun i v=>(l.keep _ v).trans (k _ (by omega)),
    l.field,l.val,l.res⟩

#print axioms seekRun

end Arm

end PortOwnerView

