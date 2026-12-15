import PortSlotExchange
import StencilClipSpec
import PortChartCopyInstalled

/-! A basis change on a restricted physical rectangle.
Padding is used only in the correctness proof.  Unused rows,
deleted slots and arbitrary external entries need not be zero. -/
namespace PortChart.SlotReplay
open Lean.Grind ParityCode ParityBridge ParityInsertAug ParityPeelMixed ParityBud
  ParityNonzero PortChart.Logical PortSlotBijection
open PortPivotSeries (ambient Legal)
open StencilClipSpec (agrees)
open StencilPivotQueue (Pairs)
open FiveStore (Mat)
open ParityInit (Table Valid)
set_option maxHeartbeats 2400000
set_option maxRecDepth 4900
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] {M A : Mat F} {R C X Y B N E : List Nat}
  {S : Labels} {xs : Pairs} {n i j : Nat} {Q : Table Nat F}

theorem cell (eq : agrees M A R C) (hi : i∈R) (hj : j∈C) :
    agrees (FiveGraft.pivot M i j) (FiveGraft.pivot A i j) R C := by
  intro x hx y hy
  simp only [FiveGraft.pivot,schur,eq i hi j hj,eq i hi y hy,eq x hx j hj,eq x hx y hy]

theorem ambientSame (eq : agrees M A R C) (rx : xs.map Prod.fst ⊆ R)
    (cy : xs.map Prod.snd ⊆ C) (g : Legal n M xs) :
    Legal n A xs ∧ agrees (ambient M xs) (ambient A xs) R C := by
  induction xs generalizing M A with
  | nil => exact ⟨True.intro,eq⟩
  | cons p ps ih =>
    obtain ⟨i,j⟩:=p
    have row : i∈R := rx List.mem_cons_self
    have col : j∈C := cy List.mem_cons_self
    rw [Legal] at g
    obtain ⟨l,r,nz,t⟩:=g
    rw [eq i row j col] at nz
    obtain ⟨good,ag⟩:=ih (cell eq row col)
      (fun _ m=>rx (List.mem_cons_of_mem _ m)) (fun _ m=>cy (List.mem_cons_of_mem _ m)) t
    exact ⟨⟨l,r,nz,good⟩,ag⟩

def chart (M : Mat F) (R C : List Nat) : Table Nat F :=
  ⟨R,C,pad R C M⟩

theorem idrow (nd : R.Nodup) (hi : i∈R) (f : Nat→F) :
    mv (column R M) R f i=f i := by
  refine Eq.trans ?_ (ParityCheck.pick R f i hi nd)
  apply congr_lin
  intro j hj
  rw [column,ite_eq_left hj]
  grind

theorem anchor (nd : (R++C).Nodup) :
    Valid (column R M) R (R++C) (fun _=>(0:Nat)) (chart M R C) := by
  obtain ⟨nr,_,sep⟩:=List.nodup_append.mp nd
  refine ⟨List.Perm.refl _,⟨rfl,nr,?_⟩,⟨?_,?_,?_⟩,?_,fun _ _ _=>Nat.le_refl _⟩
  · intro f e i hi
    exact (idrow nr hi f).symm.trans (e _ hi)
  · intro f _ i m;contradiction
  · intro i m;contradiction
  · intro i hi j hj
    have away : j∉R := fun e=>sep _ e _ hj rfl
    change mv (column R M) R (fun x=>sch (pad R C M) (fun _ _=>0) [] x j) i=_
    rw [idrow nr hi,column,ite_eq_right away,sch,pad,ite_eq_left ⟨hi,hj⟩]
    change M i j - 0=M i j
    grind
  intro i j nz
  exact Classical.byContradiction (fun e=>nz (ite_eq_right e))

def view (S : Labels) (M : Mat F) (i j : Nat) := M (slot S i) (slot S j)
def panel (S : Labels) (M : Mat F) (R C : List Nat) :=
  pad (R.map (slot S)) (C.map (slot S)) M

structure Ready (n : Nat) (S : Labels) (M A : Mat F) (R C : List Nat) : Prop where
  nd : (R++C).Nodup
  safe : Disjoint S
  room : ∀i∈R++C,slot S i<n
  row : ∀i∈R,(S i).row=true
  col : ∀i∈C,(S i).row=false
  agree : agrees A (view S M) R C

theorem Ready.image (p : Ready n S M A R C) :
    Image (column R A) R (R++C) n (panel S M R C) S (chart A R C) := by
  refine ⟨anchor p.nd,p.nd,fun _ _ e=>PortSlotBijection.injective p.safe (congrArg Position.slot e),
    p.room,p.row,p.col,?_,?_⟩
  · intro i hi j hj
    change pad (R.map _) (C.map _) M (slot S i) (slot S j)=pad R C A i j
    rw [pad,ite_eq_left ⟨List.mem_map_of_mem hi,List.mem_map_of_mem hj⟩,pad,ite_eq_left ⟨hi,hj⟩]
    exact (p.agree _ hi _ hj).symm
  intro i j nz
  have atCell : i∈R.map (slot S) ∧ j∈C.map (slot S) :=
    Classical.byContradiction (fun e=>nz (ite_eq_right e))
  exact ⟨List.mem_map.mp atCell.1,List.mem_map.mp atCell.2⟩

theorem Ready.begin (nd : (R++C).Nodup) (room : ∀i∈R++C,i<n) (eq : agrees A M R C) :
    Ready n (initial R) M A R C := by
  refine ⟨nd,start _,room,?_,?_,eq⟩
  · intro i hi; simp [initial,hi]
  intro j hj
  have off : j∉R := fun e=>(List.nodup_append.mp nd).2.2 _ e _ hj rfl
  simp [initial,off]

#print axioms cell
#print axioms ambientSame
#print axioms idrow
#print axioms anchor
#print axioms Ready.image
#print axioms Ready.begin
end PortChart.SlotReplay
