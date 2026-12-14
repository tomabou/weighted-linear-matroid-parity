import PortChartRecutTint
/-! Membership test obtained from a purchased older mask. Apart from
the tagged bud, the row is only read on that owner's current axes. -/
namespace PortEpoch.Physical.Recut
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun Arena limit mark)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live)
open PortFreshBank (top)
open ForestLine.Executable (Desk Book Frontline Cutout trim Fork Shelf)
open ParitySenderTrack (Way start finish)
open PortOwnerView (AwakeView)
open PortArm (Directory Marked)
open PortArm.Stack (Journey Rise Sound Result)
open ParityUnits (Units)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {t : Table} {u : Input F P} {x y z : Ctrl F P}
  {N T R r k i j p q t₀ b₀ : Nat} {s s₁ s₂ : Store F}
  {a d : Desk F P} {ms ds:Nat→Option Nat} {b : Units a.s.g Nat}
  {c:Cutout} {xs ys zs:List Nat} {sc:Scalars P}

open PortRoster (Roster Encoded Shows)
open PortFreshBank (Space Stored)
open PortScanArena (Masked Protected Guard)
open PortArm.Donor (Tagged Parcel)
open PortClip (BatchFrame)
open ForestLine.Executable.Desk (Response)
variable {rr:Roster} {K:Nat} {A : Recipe .rect (2*K) (4*K+1)}

open PortSeat (Hooks Locked handle depot)
open PortGauge.Trim.Yard (vault)
open PortSwing (setupRun stripeRun nextBit plusRun)
open PortRole (Words Same bank)
open PortScrub (atStep atRun)
open PortChart.Replay (hop)
open PortArm (slot owner)
open PortClockShift (code)
open PortChart.Exit (Books)
variable {l m n e h S : Nat} {w:Books P} {routes:Nat→List Nat}



def lifted (a:Desk F P) (i:Nat) := (a.s.candidate i).toNat

structure Signal (a:Desk F P) (x:Ctrl F P) (n R l:Nat) : Prop where
  small:l<physical n
  positive:lifted a l=1
  deep:bank n R+physical n≤x.index (handle n R+l)
  same:∀i∈a.shelf.axes,a.s.g.block i=a.s.g.block l→i≠l→
    x.index (x.index (handle n R+l)+i)=lifted a i

theorem Signal.keep (sig:Signal a x n R l)
    (sep:bank n R+physical n≤handle n R) (lo:49≤R)
    (f:∀i,49≤i→bank n R+physical n≤i→y.index i=x.index i) :
    Signal a y n R l := by
  have bh:49≤bank n R:=by unfold bank;omega
  have addr:=f (handle n R+l) (by omega) (by omega)
  have old:=sig.deep
  refine ⟨sig.small,sig.positive,by rw [addr];exact old,?_⟩
  intro i m k ne
  rw [addr,f _ (by omega) (by omega)]
  exact sig.same _ m k ne

theorem Signal.shade (sig:Signal a x n R l)
    (slotEq:∀i∈a.shelf.axes,
      x.index (slot (mark n R) i)=x.index (slot (mark n R) l) ↔ a.s.g.block i=a.s.g.block l)
    (mi:i∈a.shelf.axes) :
    Recut.shade x n R (x.index (handle n R+l)) l i =
    if a.s.g.block i=a.s.g.block l then lifted a i else x.index (bank n R+i) := by
  rw [Recut.shade]
  by_cases eq:i=l
  · subst i;rw [ite_eq_left rfl,ite_eq_left rfl,sig.positive]
  simp only [ite_eq_right eq,slotEq _ mi]
  split
  · rename_i active
    exact sig.same _ mi active eq
  rfl

structure Stroke (x y:Ctrl F P) (n R:Nat) : Prop where
  fixed:∀i,i≠11→i≠19→i≠22→i<28∨35<i→i<bank n R∨bank n R+physical n≤i→
    y.index i=x.index i
  field:y.field=x.field
  val:y.value=x.value
  res:y.result=x.result

theorem Stroke.refl (x:Ctrl F P) (n R:Nat) : Stroke x x n R :=
  ⟨fun _ _ _ _ _ _=>rfl,rfl,rfl,rfl⟩

theorem Stroke.trans (f:Stroke x y n R) (g:Stroke y z n R) : Stroke x z n R :=
  ⟨fun i a b c d e=>(g.fixed i a b c d e).trans (f.fixed i a b c d e),
    g.field.trans f.field,g.val.trans f.val,g.res.trans f.res⟩

theorem Stroke.high (f:Stroke x y n R) (i:Nat) (l:49≤i)
    (h:i<bank n R∨bank n R+physical n≤i) : y.index i=x.index i :=
  f.fixed i (by omega) (by omega) (by omega) (by omega) h

theorem Stroke.low (f:Stroke x y n R) (lo:49≤R) (i:Nat)
    (c:i=1∨i=12∨i=20∨i=21∨i=24∨i=25∨i=26) : y.index i=x.index i :=
  f.fixed i (by omega) (by omega) (by omega) (by omega) (by unfold bank;omega)

def stroke := (block [.get 22 19] ;;ₚ tint) ;;ₚ block [.inc 19,.inc 19]

theorem strokeRun (sc:Scalars P) (u:Input F P)
    (size:x.index 1=physical n) (ptr:x.index 12=mark n R)
    (pick:x.index (x.index 19)=l) (sig:Signal a x n R l) (lo:49≤R)
    (reg:x.index (R+298*physical n)=vault n R) (high:mark n R≤vault n R) :
    ∃y,Runs sc u stroke x y (145*physical n+30) ∧ Stroke x y n R ∧
      y.index 19=x.index 19+2 ∧ ∀i,i<physical n→
      y.index (bank n R+i)=shade x n R (x.index (handle n R+l)) l i := by
  let v:=setI x 22 (x.index (x.index 19))
  have h:Runs sc u (block [.get 22 19]) x v 1:=straight sc u _ _
  have change (i:Nat) (c:i≠22) : v.index i=x.index i:=set_ne _ _ c
  have low:49≤bank n R:=by unfold bank;omega
  have low₂:49≤handle n R:=by unfold handle;unfold mark at high;omega
  have low₃:49≤mark n R:=by unfold mark;omega
  obtain ⟨z,e,f,output⟩:=tintRun sc u ((change _ (by decide)).trans size)
    ((change _ (by decide)).trans ptr) ((show v.index 22=_ from set_eq _ _ _).trans pick)
    sig.small lo ((change _ (by omega)).trans reg) (change _ (by omega)) sig.deep high
  let y:=setI (setI z 19 (z.index 19+1)) 19 (z.index 19+2)
  have m:Runs sc u (block [.inc 19,.inc 19]) z y 2:=straight sc u z _
  have last (i:Nat) (e:i≠19) : y.index i=z.index i:=(set_ne _ _ e).trans (set_ne _ _ e)
  refine ⟨y,((h.seq e).seq m).mono (by omega),⟨fun i a b c d t=>(last _ b).trans ((f.same _ a d t).trans
    (change _ c)),f.field,f.val,f.res⟩,?_,?_⟩
  · exact (set_eq _ _ _).trans (congrArg (·+2) ((f.same 19 (by decide) (by decide)
      (by omega)).trans (change _ (by decide))))
  intro i hi
  rw [last _ (by omega),output _ hi,shade,shade,
    change (slot _ i) (by unfold slot;omega),change (slot _ l) (by unfold slot;omega),
    change (bank n R+i) (by omega),change (x.index (handle n R+l)+i) (by have :=sig.deep;omega)]

#print axioms Signal.keep
#print axioms Signal.shade
#print axioms Stroke.refl
#print axioms Stroke.trans
#print axioms Stroke.high
#print axioms Stroke.low
#print axioms strokeRun
end PortEpoch.Physical.Recut
