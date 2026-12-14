import PortArmHarvest
import PortArmDonorPrep
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Register-independent staging of the donor list above the immutable
chart. Only the endpoint and actual words belong to the payload; all
other chart and arena cells are framed. -/
namespace PortArm
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortChart.Replay (Untouched jumped hop hopRun)
open StencilPort (header)
open TensorBlocks (Table)
open PortBill (physical)
open PortScanArena (mark dynamic Stays Arena)
set_option maxHeartbeats 920000
set_option maxRecDepth 5000
variable {F P : Type} {x y z : Ctrl F P} {u : Input F P} {tab : Table}
  {N A B T L D t b i j p q k R : Nat} {f : Nat→Nat} {g : Nat→Bool}

open PortChart.Exit.Sweeper.Evict (roster pick pairs)
open PortRoster.Stem (encode)
namespace Donor
variable {tag : Nat→Option Nat} {keys ds : List Nat} {seat : Option Nat} {a d : Nat}
open StencilPivotQueue (words)

structure Parcel (T N : Nat) (ds : List Nat) (x : Ctrl F P) : Prop where
  fit : ds.length≤N
  ptr : x.index (head T N)=tailAt T N ds
  data : words (tape x) (head T N+1) (pairs ds)

theorem Parcel.copy (h : Parcel T N ds x)
    (same : ∀ i,head T N≤i→i<last T N→y.index i=x.index i) : Parcel T N ds y := by
  have fit := h.fit
  refine ⟨fit,(same _ (Nat.le_refl _) (by unfold head last;omega)).trans h.ptr,?_⟩
  apply StencilPivotQueue.copy h.data
  intro i lo hi
  simp only [pairs,List.length_map,head] at hi
  exact same _ (by omega) (by unfold last;omega)

def publish := block [.save 20 14]
def gather := place ;;ₚ program ;;ₚ publish

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

theorem publishRun (sc : Scalars P) (u : Input F P)
    (st : State T N k N tag keys seat x y) :
    ∃ z, Runs sc u publish y z 1 ∧ Clean T N x z ∧
      Tagged T N z (next tag keys k seat) ∧ Parcel T N (roster tag keys N) z := by
  let ds := roster tag keys N
  let z := setI y (head T N) (tailAt T N ds)
  have h : act sc y (.save 20 14)=z := by rw [act,st.loc.target,st.cursor]
  have r := straight sc u y [.save 20 14]
  rw [after,h] at r
  have f : Clean T N y z := by
    refine ⟨?_,rfl,rfl,rfl⟩
    intro i _ far
    unfold bank last at far
    exact set_ne _ _ (by unfold head;omega)
  refine ⟨z,r,st.clean.trans f,?_,PortChart.Exit.Sweeper.Evict.room _ _ _,set_eq _ _ _,?_⟩
  · intro j hj
    exact (set_ne _ _ (by unfold head bank;omega)).trans (st.done _ hj)
  exact StencilPivotQueue.copy st.written (fun _ l _=>set_ne _ _ (by omega))

theorem collect (sc : Scalars P) (u : Input F P) (lo : 37≤T)
    (dim : x.index 1=N) (start : x.index 12=T) (zero : x.index 11=0)
    (m : Painted T N x keys) (old : Tagged T N x tag)
    (leader : x.index 26=owner T N k)
    (prev : x.index 24=encode seat) (bud : x.index 23=b) :
    ∃ z, Runs sc u gather x z (53*N+18) ∧ Clean T N x z ∧
      Tagged T N z (next tag keys k (seat.map fun _=>b)) ∧
      Parcel T N (roster tag keys N) z := by
  obtain ⟨v,c,h,key⟩ := role sc u prev bud zero
  obtain ⟨a,e,k,pos,pt⟩ := prepareRun sc u ((h.same _ (by decide)).trans start)
    ((h.same _ (by decide)).trans dim) key ((h.same _ (by decide)).trans leader)
  have f : Clean T N x a := ⟨fun _ i _=>(k.same _ i).trans (h.same _ (by omega)),
    k.field.trans h.field,k.val.trans h.val,k.res.trans h.res⟩
  have marks : Painted T N a keys :=
    fun _ i=>(f.keep _ (by unfold owner;omega) (by unfold owner bank;omega)).trans (m _ i)
  have prevTag : Tagged T N a tag :=
    fun _ i=>(k.same _ (by unfold bank;omega)).trans
      ((h.same _ (by unfold bank;omega)).trans (old _ i))
  obtain ⟨y,work,st⟩ := sweepRun sc u lo marks prevTag pos pt
  obtain ⟨z,print,g,wrote,ready⟩ := publishRun sc u st
  exact ⟨z,((c.seq e).seq (work.seq print)).mono (by omega),f.trans g,wrote,ready⟩

#print axioms Parcel.copy
#print axioms collect
end Donor
end PortArm
