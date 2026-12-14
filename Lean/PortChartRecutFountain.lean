import PortChartRecutRows
/-! Keep the hot fork header through the stripe sweep, with data driven
rewind of the donor stream and a literal stack save of register 28. -/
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



open PortArm.Donor (head tailAt last)

def fetch := (PortScrub.atStep 19 12 9) ;;ₚ block [.get 20 19,.inc 19,.mov 21 28]

structure Waiting (x y : Ctrl F P) : Prop where
  same : ∀ i,i≠11→i<19 ∨ 21<i→y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem fetchRun (sc:Scalars P) (u:Input F P) (dim:x.index 1=N)
    (root:x.index 12=T) (low:49≤T) :
    ∃y,Runs sc u fetch x y (12*N+6) ∧ Waiting x y ∧ y.index 19=head T N+1 ∧
      y.index 20=x.index (head T N) ∧ y.index 21=x.index 28 := by
  obtain ⟨v,g,f⟩:=atRun sc u x 19 12 9 (by decide) (by decide)
  have p:v.index 19=head T N:=by rw [f.sum,root,dim,Nat.mul_comm N];rfl
  let y:=setI (setI (setI v 20 (x.index (head T N))) 19 (head T N+1)) 21 (x.index 28)
  have a:Runs sc u (block [.get 20 19,.inc 19,.mov 21 28]) v y 3:=by
    have h:=straight sc u v [.get 20 19,.inc 19,.mov 21 28]
    simp only [after,act,p,set_ne _ _ (show 19≠20 by decide),
      set_ne _ _ (show 28≠19 by decide),set_ne _ _ (show 28≠20 by decide),
      f.fix (head T N) (by unfold head;omega) (by unfold head;omega),f.fix 28 (by decide) (by decide)] at h
    exact h
  rw [dim] at g
  refine ⟨y,(g.seq a).mono (by omega),⟨?_,f.field,f.val,f.res⟩,?_,?_,set_eq _ _ _⟩
  · intro i e h
    exact (set_ne _ _ (by omega)).trans ((set_ne _ _ (by omega)).trans
      ((set_ne _ _ (by omega)).trans (f.fix _ (by omega) e)))
  · exact (set_ne _ _ (by decide)).trans (set_eq _ _ _)
  exact (set_ne _ _ (by decide)).trans ((set_ne _ _ (by decide)).trans (set_eq _ _ _))

def fountain := (fetch ;;ₚ rowLoop) ;;ₚ block [.mov 28 21]
def fountainFee (n k:Nat) := 12*physical n+6+rowCost n k+1

theorem fountainRun (sc:Scalars P) (u:Input F P) (lo:49≤R) (pos:0<physical n)
    (size:x.index 1=physical n) (ptr:x.index 12=mark n R)
    (reg:x.index (R+298*physical n)=vault n R) (high:R+312*physical n≤vault n R)
    (bd:∀i∈a.shelf.axes,i<physical n) (read:Synced a n R x)
    (signals:∀l∈xs,l∈a.shelf.axes ∧ Signal a x n R l)
    (stream:Parcel (mark n R) (physical n) xs x) :
    ∃y,Runs sc u fountain x y (fountainFee n xs.length) ∧ PortRole.CutSafe n R x y ∧
      Painted a n R x y xs := by
  have basin:bank n R+physical n≤handle n R:=by unfold handle bank;omega
  have floor:49≤bank n R:=by unfold bank;omega
  have cl:49≤mark n R:=by unfold mark;omega
  have room:=stream.fit
  obtain ⟨m,e,g,fi,la,recorded⟩:=fetchRun sc u size ptr cl
  have sign:∀l∈xs,l∈a.shelf.axes ∧ Signal a m n R l:=by
    intro l h
    exact ⟨(signals l h).1,(signals l h).2.keep basin lo (fun _ _ _=>g.same _ (by omega) (by omega))⟩
  have ready:=read.copy bd lo (y:=m) (fun _ _ _=>g.same _ (by omega) (by omega))
  have dat:Parcel (mark n R) (physical n) xs m:=stream.copy
    (fun _ _ _=>g.same _ (by unfold head at *;omega) (by unfold head at *;omega))
  obtain ⟨z,b,f,ink⟩:=rowRun sc u lo ((g.same _ (by decide) (by decide)).trans size)
    ((g.same _ (by decide) (by decide)).trans ptr)
    ((g.same _ (by omega) (by omega)).trans reg) (by unfold mark;omega) basin bd ready sign
    (by unfold head;omega) (by unfold head bank mark;omega) fi (la.trans stream.ptr) dat.data
  let y:=setI z 28 (z.index 21)
  have mov:Runs sc u (block [.mov 28 21]) z y 1:=straight sc u z _
  have keep (i:Nat) (h:i<10 ∨ 37<i)
      (k:i<bank n R ∨ bank n R+physical n≤i) : y.index i=x.index i:=
    (set_ne _ _ (by omega)).trans ((f.fixed i (by omega) (by omega) (by omega)
      (by omega) k).trans (g.same _ (by omega) (by omega)))
  refine ⟨y,(e.seq b).seq mov,⟨⟨keep,f.val.trans g.val,f.field.trans g.field,
    f.res.trans g.res⟩,?_⟩,?_⟩
  · intro i l h
    by_cases eq:i=28
    · subst i;exact (set_eq _ _ _).trans ((f.low lo 21 (by decide)).trans recorded)
    exact (set_ne _ _ eq).trans ((f.fixed i (by omega) (by omega) (by omega)
      (by omega) (by omega)).trans (g.same _ (by omega) (by omega)))
  intro i mi
  rw [show y.index (bank n R+i)=z.index (bank n R+i) from set_ne _ _ (by omega),
    ink i mi,g.same _ (by omega) (by omega)]

#print axioms fetchRun
#print axioms fountainRun
end PortEpoch.Physical.Recut
