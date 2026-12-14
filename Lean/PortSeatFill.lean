import PortSeatScatter
/-! Initialize a fixed interval; raw streams may contain arbitrary holes. -/
namespace PortSeat
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open ForestLine.Executable (Book Frontline Shelf Desk)
open PortChart.Replay (Untouched hop hopRun jumped)
open PortGauge.Form (Raw Patch fixed)
open PortGauge.Trim (rawMove Region)
open PortArm.Stack (Keep)
open PortRoster (Roster Layout Slot Encoded Shows)
set_option maxHeartbeats 1400000
set_option maxRecDepth 4800
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E H J K L M N R S T U V W X Y Z : Nat}
  {xs ys rs cs : List Nat} {f : Frontline F P} {a : Desk F P} {g : Shelf F}
  {p₀ : Region}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P}

def wipeOne := block [.save 27 30,.inc 27,.inc 11]
def wipe (k : Nat) :=
  block [.lit 11 0,.mov 27 12,.lit 30 k] ;;ₚ loop (.le 1 11) wipeOne

structure Filling (x y : Ctrl F P) (T k i : Nat) : Prop extends Patch x y T (T+i) where
  data : ∀j<i,y.index (T+j)=k
  count : y.index 11=i
  cursor : y.index 27=T+i
  item : y.index 30=k

theorem Filling.next (sc : Scalars P) (u : Input F P) (h : Filling x y T k i)
    (lo : 49≤T) :
    ∃z,Runs sc u wipeOne y z 3 ∧ Filling x z T k (i+1) := by
  let z := setI (setI (setI y (T+i) k) 27 (T+i+1)) 11 (i+1)
  have eq : after sc y [.save 27 30,.inc 27,.inc 11] = z := by
    simp only [after,act,h.cursor,h.item]
    rw [set_ne _ _ (by omega),h.cursor,set_ne _ _ (by omega),set_ne _ _ (by omega),h.count]
  have a : Runs sc u wipeOne y z 3 := eq ▸ straight sc u y [.save 27 30,.inc 27,.inc 11]
  refine ⟨z,a,⟨⟨?_,h.field,h.val,h.result⟩,?_,set_eq _ _ _,
    (set_ne _ _ (by decide)).trans (set_eq _ _ _),?_⟩⟩
  · intro j b l
    have d := h.ix j b (by omega)
    unfold fixed at b
    unfold z;rw [set_ne _ _ (by omega),set_ne _ _ (by omega),set_ne _ _ (by omega),d]
  · intro j b
    unfold z;rw [set_ne _ _ (by omega),set_ne _ _ (by omega)]
    by_cases e : j=i
    · subst j;rw [set_eq]
    rw [set_ne _ _ (by omega),h.data _ (by omega)]
  unfold z;rw [set_ne _ _ (by omega),set_ne _ _ (by omega),set_ne _ _ (by omega),h.item]

theorem wipeRun (sc : Scalars P) (u : Input F P) (k : Nat)
    (lo : 49≤T) (start : x.index 12=T) (dim : x.index 1=N) :
    ∃y,Runs sc u (wipe k) x y (5*N+4) ∧ Patch x y T (T+N) ∧
      ∀i<N,y.index (T+i)=k := by
  let v := setI (setI (setI x 11 0) 27 (x.index 12)) 30 k
  have l : Filling x v T k 0 := by
    refine ⟨⟨?_,rfl,rfl,rfl⟩,fun _ m=>False.elim (by omega),rfl,start,rfl⟩
    intro i f _;unfold fixed at f
    unfold v;rw [set_ne _ _ (by omega),set_ne _ _ (by omega),set_ne _ _ (by omega)]
  obtain ⟨y,z,g⟩ := iterate (sc:=sc) (u:=u) (n:=N) (k:=3) (d:=.le 1 11)
    (body:=wipeOne) (fun i z=>Filling x z T k i) l
    (fun _ lt _ q=>⟨by rw [test,q.count,q.low lo (by decide) (by decide),dim];omega,
      q.next sc u lo⟩)
    (fun _ q=>by rw [test,q.count,q.low lo (by decide) (by decide),dim];omega)
  have p : Runs sc u (block [.lit 11 0,.mov 27 12,.lit 30 k]) x v 3 := straight sc u x _
  exact ⟨y,(p.seq z).mono (by omega),g.toPatch,g.data⟩

theorem splitRaw (raw : Raw x X (rs++cs)) : Raw x X rs ∧ Raw x (X+rs.length) cs := by
  induction rs generalizing X with
  | nil => exact ⟨trivial,raw⟩
  | cons i rs ih =>
    obtain ⟨a,b⟩:=ih raw.2
    refine ⟨⟨raw.1,a⟩,?_⟩
    rw [List.length_cons,show X+(rs.length+1)=X+1+rs.length by omega]
    exact b

#print axioms Filling.next
#print axioms wipeRun
#print axioms splitRaw

end PortSeat
