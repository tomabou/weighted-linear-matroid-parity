import PortGrowthStripes
import PortArchiveRun
/-! Reversal of a signed unit, in the same flat tape as its old route. The donor
is made minus even if the old route happened to contain it. -/
namespace PortSwing
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open ForestLine.Executable (Book Frontline Shelf Desk Cutout Fork)
open PortChart.Replay (Untouched hop hopRun jumped)
open PortArm.Stack (Keep)
open PortRoster (Roster Layout Slot Encoded Shows)
open PortChart.Exit (Books Vault OpenPhase area)
open PortChart.Exit.Reopen (bud tip)
open PortRole (Words bank)
open PortClockShift (code)
open PortScanArena (Arena mark)
open PortFreshBank (Space)
open PortArm (Directory slot owner Marked)
open PortSeat (Locator Locked Hooks Held Owns ownerIndex handle depot table freshMask freshStripe headMasks)
open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files.Repair (Registry)
set_option maxHeartbeats 1300000
set_option maxRecDepth 4800
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E H J K L M N O G R S T U V W X Y Z : Nat}
  {xs ys rs cs : List Nat} {f : Frontline F P} {a : Desk F P} {g : Shelf F}
  {c : Cutout} {w : Books P} {routes : Nat→List Nat} {rr : Roster}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

def nextBit (x : Ctrl F P) (T B S O d i : Nat) :=
  if i=d then 0 else if x.index (slot T i)=O then x.index (S+i) else x.index (B+i)

structure Beam (x : Ctrl F P) (N T B S O d i : Nat) : Prop where
  size : x.index 1=N
  bud : x.index 22=d
  label : x.index 28=slot T i
  role : x.index 29=B+i
  old : x.index 30=S+i
  current : x.index 31=i
  target : x.index 32=O

def fetch := block [.get 33 28] ;;ₚ
  equal 31 22 (block [.lit 35 0]) (equal 33 32 (block [.get 35 30]) (block [.get 35 29]))
def shiftOps : List Atom := [.inc 28,.inc 28,.inc 29,.inc 30,.inc 31]
def scatter := (fetch ;;ₚ block [.save 29 35]) ;;ₚ block shiftOps

theorem branch {p₁ p₂ : Cmd} (i j : Nat) (left : Runs sc u p₁ x (setI x 35 l) k)
    (right : Runs sc u p₂ x (setI x 35 p) n) :
    Runs sc u (equal i j p₁ p₂) x
      (setI x 35 (if x.index i=x.index j then l else p)) (max k n+3) := by
  by_cases e : x.index i=x.index j
  · rw [ite_eq_left e]
    exact (Runs.eq e left p₂).mono (by omega)
  rw [ite_eq_right e]
  exact (Runs.ne e right p₁).mono (by omega)

theorem fetchRun (sc : Scalars P) (u : Input F P) (a : Beam x N T B S O d i)
    (lo : 49≤B) (hi : B≤S) :
    ∃ y, Runs sc u fetch x y 8 ∧ Untouched x y 33 35 ∧ y.index 35=nextBit x T B S O d i := by
  let v := setI x 33 (x.index (slot T i))
  have r : Runs sc u (block [.get 33 28]) x v 1:=by
    have g:=straight sc u x [.get 33 28]
    simp only [after,act,a.label] at g
    exact g
  have z : Runs sc u (block [.lit 35 0]) v (setI v 35 0) 1:=straight sc u v _
  have s : Runs sc u (block [.get 35 30]) v (setI v 35 (v.index (v.index 30))) 1:=straight sc u v _
  have b : Runs sc u (block [.get 35 29]) v (setI v 35 (v.index (v.index 29))) 1:=straight sc u v _
  have g := branch 31 22 z (branch 33 32 s b)
  have e (j) (ne : j ≠ 33) : v.index j=x.index j:=set_ne _ _ ne
  rw [e 31 (by decide),a.current,e 22 (by decide),a.bud,show v.index 33=_ from set_eq x 33 (x.index (slot T i)),
    e 32 (by decide),a.target,e 30 (by decide),a.old,e 29 (by decide),a.role,e (S+i) (by omega),
    e (B+i) (by omega)] at g
  exact ⟨_,r.seq g,⟨fun j h=>(set_ne _ _ (by omega)).trans (e _ (by omega)),rfl,rfl,rfl⟩,set_eq _ _ _⟩

theorem shiftRun (sc : Scalars P) (u : Input F P) (a : Beam x N T B S O d i) :
    ∃ y,Runs sc u (block shiftOps) x y 5 ∧ Untouched x y 28 31 ∧ Beam y N T B S O d (i+1) := by
  refine ⟨_,straight sc u x shiftOps,⟨?_,rfl,rfl,rfl⟩,
    ⟨a.size,a.bud,?_,?_,?_,?_,a.target⟩⟩
  · intro j p;simp only [after,shiftOps,act];repeat rw [set_ne _ _ (by omega)]
  · change x.index 28+1+1=_;rw [a.label];unfold slot;omega
  · change x.index 29+1=_;rw [a.role,Nat.add_assoc]
  · change x.index 30+1=_;rw [a.old,Nat.add_assoc]
  · change x.index 31+1=_;rw [a.current]

theorem scatterRun (sc : Scalars P) (u : Input F P) (a : Beam x N T B S O d i)
    (lo : 49≤B) (hi : B≤S) :
    ∃ y, Runs sc u scatter x y 14 ∧ Keep x y 28 35 (B+i) (B+i+1) ∧
      Beam y N T B S O d (i+1) ∧ y.index (B+i)=nextBit x T B S O d i := by
  obtain ⟨v,j,p,r⟩:=fetchRun sc u a lo hi
  let b:=setI v (B+i) (v.index 35)
  have w : Runs sc u (block [.save 29 35]) v b 1:=by
    have g:=straight sc u v [.save 29 35]
    simp only [after,act,p.same 29 (by decide),a.role] at g
    exact g
  have same (l) (lt : l<33) : b.index l=x.index l:=
    (set_ne _ _ (by omega)).trans (p.same _ (by omega))
  have c : Beam b N T B S O d i:=⟨(same _ (by decide)).trans a.size,(same _ (by decide)).trans a.bud,
    (same _ (by decide)).trans a.label,(same _ (by decide)).trans a.role,(same _ (by decide)).trans a.old,
    (same _ (by decide)).trans a.current,(same _ (by decide)).trans a.target⟩
  obtain ⟨y,v',e,q⟩:=shiftRun sc u c
  exact ⟨y,(j.seq w).seq v',⟨fun l g m=>(e.same _ (by omega)).trans
     ((set_ne _ _ (by omega)).trans (p.same _ (by omega))),e.field.trans p.field,
     e.val.trans p.val,e.res.trans p.res⟩,q,(e.same _ (by omega)).trans ((set_eq _ _ _).trans r)⟩

#print axioms branch
#print axioms fetchRun
#print axioms shiftRun
#print axioms scatterRun

end PortSwing
