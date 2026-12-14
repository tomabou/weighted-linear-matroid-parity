import PortArmOpen
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Local physical activation of an idle block. Exactly one predecessor
pointer and one receiver label change. Both are read from the actual
ordered triggering pair. -/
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

open ForestLine.Executable (Book Desk Cutout trim)
namespace Stack
variable {s : Book P} {z₀ z₁ xs ys : List Nat} {E H V J a c d e h r : Nat}


open ForestLine.Executable (Roster)

def origin := block [.mov 28 12,.mov 26 12] ;;ₚ hop 28 30 2 ;;ₚ hop 26 31 2 ;;ₚ
  block [.get 26 26,.mov 23 31]
def wake := origin ;;ₚ block update

theorem activate (h : Patched x y (owner T N (s.g.block j))) (lo : 36<T)
    (prev : x.index 28=slot T i) (gate : x.index 23=j)
    (old : Directory T N x s) (p : Roster) :
    Directory T N y (s.wake p i j) := by
  refine ⟨⟨old.slots.bounded,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · intro k m
    exact (h.keep _ (by unfold slot;omega) (by unfold slot owner;omega)
      (by unfold slot owner;omega)).trans (old.slots.addr k m)
  · intro k m
    rw [h.keep _ (by unfold slot;omega) (by unfold slot owner;omega)
      (by unfold slot owner;omega),old.slots.name k m]
  · intro k m
    by_cases eq : k=s.g.block j
    · subst k
      rw [h.prev,prev];simp [Book.wake,pointer]
    rw [h.keep _ (by unfold owner;omega) (by unfold owner;omega)
      (by unfold owner;omega),old.links.prev _ m];simp [Book.wake,eq]
  · intro k m
    by_cases eq : k=s.g.block j
    · subst k
      rw [h.gate,gate];simp [Book.wake]
    rw [h.keep _ (by unfold owner;omega) (by unfold owner;omega)
      (by unfold owner;omega),old.links.gate _ m];simp [Book.wake,eq]
  intro k m
  rw [h.keep _ (by unfold owner;omega) (by unfold owner;omega)
    (by unfold owner;omega),old.links.name _ m]


variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]


theorem originRun (sc : Scalars P) (u : Input F P) (low : 36<T)
    (d : Directory T N x s) (i₀ : x.index 30=i) (j₀ : x.index 31=j)
    (sm : i<N) (sn : j<N) (base : x.index 12=T) :
    ∃ y, Runs sc u origin x y (10*N+8) ∧ Untouched x y 10 36 ∧ y.index 28=slot T i ∧
      y.index 26=owner T N (s.g.block j) ∧ y.index 23=j := by
  let b := after sc x [.mov 28 12,.mov 26 12]
  have e : Runs sc u (block [.mov 28 12,.mov 26 12]) x b 2 := straight sc u _ _
  have g := hopRun sc u b 28 30 2 (by decide) (by decide) (by decide)
  rw [show b.index 30=i by simp [b,after,act,setI,put,i₀]] at g
  let c := jumped b 28 2 i
  have f := hopRun sc u c 26 31 2 (by decide) (by decide) (by decide)
  rw [show c.index 31=j by simp [c,b,jumped,after,act,setI,put,j₀]] at f
  let v := jumped c 26 2 j
  have stay : Untouched x v 10 36 := by
    refine ⟨?_,rfl,rfl,rfl⟩
    intro l h;simp only [v,c,b,jumped,after,act];repeat rw [set_ne _ _ (by omega)]
  have ptr : v.index 26=slot T j := by
    simp [v,c,b,jumped,after,act,setI,put,slot,base,Nat.mul_comm]
  have left : v.index 28=slot T i := by
    simp [v,c,b,jumped,after,act,setI,put,slot,base,Nat.mul_comm]
  have label : v.index 31=j := by simp [v,c,b,jumped,after,act,setI,put,j₀]
  have owner' := (stay.same (slot T j) (by unfold slot;omega)).trans (d.slots.addr _ sn)
  let y := after sc v [.get 26 26,.mov 23 31]
  have q : Runs sc u (block [.get 26 26,.mov 23 31]) v y 2 := straight sc u _ _
  refine ⟨y,(e.seq (g.seq (f.seq q))).mono (by omega),⟨?_,rfl,rfl,rfl⟩,?_,?_,?_⟩
  · intro l h;exact (set_ne _ _ (by omega)).trans ((set_ne _ _ (by omega)).trans (stay.same _ h))
  all_goals simp [y,after,act,setI,put,ptr,left,label,owner']

theorem wakeRun (sc : Scalars P) (u : Input F P) (low : 36<T)
    (d : Directory T N x s) (i₀ : x.index 30=i) (j₀ : x.index 31=j)
    (sm : i<N) (sn : j<N) (base : x.index 12=T) (p : Roster) :
    ∃ y, Runs sc u wake x y (10*N+13) ∧ Keep x y 10 36 T (limit T N) ∧
      Directory T N y (s.wake p i j) := by
  obtain ⟨b,e,m,prev,l,g⟩ := originRun sc u low d i₀ j₀ sm sn base
  obtain ⟨y,f,n⟩ := patch sc u l (by unfold owner;omega)
  have v := d.copy (y:=b) (fun _ j _=>m.same _ (by omega))
  have bound := d.slots.bounded _ sn
  refine ⟨y,(e.seq f).mono (by omega),⟨?_,n.field.trans m.field,n.val.trans m.val,n.res.trans m.res⟩,
    activate n low prev g v p⟩
  intro k h left
  unfold limit at left
  exact (n.keep _ (by omega) (by unfold owner;omega) (by unfold owner;omega)).trans (m.same _ h)

#print axioms wakeRun
end Stack
end PortArm
