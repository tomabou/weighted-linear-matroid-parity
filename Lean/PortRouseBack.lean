import PortRouseView
namespace PortRouse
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

variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {st : FiveStore.Store F} {b : Desk F P} {labels : Nat→Option Nat}
  {num past : Nat→Nat} {storage : Nat→Nat→List Nat}
open PortChart.Exit (Station Mirror Library)
open PortOwnerView (AwakeView reshape)
open PortGauge.Trim.Yard.Files.Repair (Ready)
open PortRefresh (Plan)
open PortArm.Donor (Tagged)
open PortRoster.Stem (encode)
open PortScrub (atStep atRun)

open PortSwing (Beam Room branch shiftOps shiftRun)
def nextBit (x : Ctrl F P) (T B _S O d i : Nat) :=
  if i=d then 1 else if x.index (slot T i)=O then 0 else x.index (B+i)

def fetch := block [.get 33 28] ;;ₚ
  equal 31 22 (block [.lit 35 1]) (equal 33 32 (block [.lit 35 0]) (block [.get 35 29]))
def scatter := (fetch ;;ₚ block [.save 29 35]) ;;ₚ block shiftOps

theorem fetchRun (sc : Scalars P) (u : Input F P) (a : Beam x N T B S O d i)
    (lo : 49≤B) (_hi : B≤S) :
    ∃ y, Runs sc u fetch x y 8 ∧ Untouched x y 33 35 ∧ y.index 35=nextBit x T B S O d i := by
  let v := setI x 33 (x.index (slot T i))
  have r : Runs sc u (block [.get 33 28]) x v 1:=by
    have g:=straight sc u x [.get 33 28]
    simp only [after,act,a.label] at g
    exact g
  have z : Runs sc u (block [.lit 35 1]) v (setI v 35 1) 1:=straight sc u v _
  have s : Runs sc u (block [.lit 35 0]) v (setI v 35 0) 1:=straight sc u v _
  have b : Runs sc u (block [.get 35 29]) v (setI v 35 (v.index (v.index 29))) 1:=straight sc u v _
  have g := branch 31 22 z (branch 33 32 s b)
  have e (j) (ne : j ≠ 33) : v.index j=x.index j:=set_ne _ _ ne
  rw [e 31 (by decide),a.current,e 22 (by decide),a.bud,show v.index 33=_ from set_eq x 33 (x.index (slot T i)),
    e 32 (by decide),a.target,e 29 (by decide),a.role,
    e (B+i) (by omega)] at g
  exact ⟨_,r.seq g,⟨fun j h=>(set_ne _ _ (by omega)).trans (e _ (by omega)),rfl,rfl,rfl⟩,set_eq _ _ _⟩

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

structure Stripe (x y : Ctrl F P) (T B S O d i : Nat) : Prop
    extends Keep x y 28 35 B (B+i) where
  output : ∀j,j<i→y.index (B+j)=nextBit x T B S O d j

theorem Stripe.next (f : Stripe x y T B S O d i) (h : Room N T B S)
    (l : i<N) (step : Keep y z 28 35 (B+i) (B+i+1)) (out : z.index (B+i)=nextBit y T B S O d i) :
    Stripe x z T B S O d (i+1) := by
  obtain ⟨a,b,c⟩:=h
  refine ⟨⟨fun j w u=>(step.same j w (by omega)).trans (f.same j w (by omega)),
    step.field.trans f.field,step.val.trans f.val,step.res.trans f.res⟩,?_⟩
  intro j k
  by_cases e:i=j
  · subst j
    have g : y.index (slot T i)=x.index (slot T i) := f.same _ (by unfold slot;omega) (by unfold slot;omega)
    rw [out,nextBit,nextBit,g,f.same (B+i) (by omega) (by omega)]
  exact (step.same _ (by omega) (by omega)).trans (f.output _ (by omega))

def stripe := loop (.le 1 31) scatter
theorem stripeRun (sc : Scalars P) (u : Input F P)
    (a : Beam x N T B S O d 0) (h : Room N T B S) :
    ∃y,Runs sc u stripe x y (N*16+1) ∧ Stripe x y T B S O d N := by
  let I (i : Nat) (v : Ctrl F P) := Beam v N T B S O d i ∧ Stripe x v T B S O d i
  have init : I 0 x:=⟨a,⟨Keep.refl _ _ _ _ _,fun _ l=>by omega⟩⟩
  have step (i) (l : i<N) (y : Ctrl F P) (g : I i y) :
      ¬test y (.le 1 31) ∧ ∃z,Runs sc u scatter y z 14 ∧ I (i+1) z := by
    have lo:=h.start
    have a₀:=h.endSlot
    have b:=h.outside
    obtain ⟨z,w,f,t,p⟩:=scatterRun sc u g.1 (by omega) (by omega)
    refine ⟨?_,z,w,t,g.2.next h l f p⟩
    rw [test,g.1.size,g.1.current];omega
  have done (y) (s : I N y) : test y (.le 1 31) := by
    rw [test,s.1.size,s.1.current];omega
  obtain ⟨y,k,_,e⟩:=iterate I init step done
  exact ⟨_,k,e⟩

#print axioms fetchRun
#print axioms scatterRun
#print axioms Stripe.next
#print axioms stripeRun

end PortRouse
