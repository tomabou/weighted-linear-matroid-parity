import PortChartRecutSpace
import PortSwingWords
import PortRoleFold
/-! Re-expose the dormant signed ports of one consumed owner. The saved
route encodes the interior. Its external bud is automatically eligible,
even when the pre-fusion role was negative. -/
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


def correction := (atStep 33 12 24 ;;ₚ hop 33 22 1) ;;ₚ block [.lit 34 1,.save 33 34]

theorem correctionRun (sc:Scalars P) (u:Input F P)
    (size:x.index 1=physical n) (ptr:x.index 12=mark n R)
    (pick:x.index 22=l) (small:l<physical n) (lo:49≤R) :
    ∃y,Runs sc u correction x y (31*physical n+7) ∧ PortSwing.Frame x y n R ∧
      ∀i,i<physical n→y.index (bank n R+i)=if i=l then 1 else x.index (bank n R+i) := by
  obtain ⟨v,g,b⟩:=atRun sc u x 33 12 24 (by decide) (by decide)
  obtain ⟨t,f,e,p⟩:=plusRun sc u v 33 22 1 (by decide) (by decide) (by decide)
  have m:v.index 22=l:=(b.fix _ (by decide) (by decide)).trans pick
  rw [size] at g
  rw [m] at f
  rw [m,b.sum,ptr,size,Nat.mul_one,Nat.mul_comm (physical n)] at p
  have c:t.index 33=bank n R+l:=by unfold bank mark at *;omega
  let y:=setI (setI t 34 1) (bank n R+l) 1
  have a:Runs sc u (block [.lit 34 1,.save 33 34]) t y 2:=by
    have w:=straight sc u t [.lit 34 1,.save 33 34]
    simp only [after,act,set_eq,set_ne _ _ (show 33≠34 by decide),c] at w
    exact w
  have fixed (i:Nat) (o:i≠11) (u:i≠33) (v:i≠34) (h:i≠bank n R+l) :
      y.index i=x.index i:=(set_ne _ _ h).trans ((set_ne _ _ v).trans
        ((e.same _ o u).trans (b.fix _ u o)))
  refine ⟨y,((g.seq f).seq a).mono (by omega),
    ⟨fun _ _ _ _=>fixed _ (by omega) (by omega) (by omega) (by omega),
      e.field.trans b.field,e.val.trans b.val,e.res.trans b.res⟩,?_⟩
  intro i _
  by_cases eq:i=l
  · subst i;rw [ite_eq_left rfl];exact set_eq _ _ _
  rw [ite_eq_right eq];unfold bank at *
  exact fixed _ (by omega) (by omega) (by omega) (by omega)

def tint := PortSwing.cmd ;;ₚ correction

def shade (x:Ctrl F P) (n R S l i:Nat) :=
  if i=l then 1 else
    if x.index (slot (mark n R) i) = x.index (slot (mark n R) l) then x.index (S+i)
    else x.index (bank n R+i)

theorem tintRun (sc:Scalars P) (u:Input F P)
    (size:x.index 1=physical n) (ptr:x.index 12=mark n R)
    (pick:x.index 22=l) (small:l<physical n) (lo:49≤R)
    (reg:x.index (R+298*physical n)=vault n R)
    (row:x.index (handle n R+l)=S) (floor:bank n R+physical n≤S) (high:mark n R≤vault n R) :
    ∃y,Runs sc u tint x y (145*physical n+27) ∧ PortSwing.Frame x y n R ∧
      ∀i,i<physical n→y.index (bank n R+i)=shade x n R S l i := by
  have safe:49≤mark n R:=by unfold mark;omega
  have tab:x.index (mark n R+42*physical n)=vault n R:=by
    rw [show mark n R+42*physical n=R+298*physical n by unfold mark;omega,reg]
  obtain ⟨v,r₀,p,ready⟩:=setupRun sc u size ptr pick safe small tab high
  rw [show mark n R+24*physical n=bank n R by unfold mark bank;omega] at ready
  have row₀:x.index (vault n R+13*physical n+l)=S:=row
  rw [row₀] at ready
  obtain ⟨z,r₁,out⟩:=stripeRun sc u ready ⟨safe,by unfold mark bank;omega,floor⟩
  have fr:PortSwing.Frame x z n R:=⟨fun i g f c=>(out.same i f c).trans (p.same i g f),
    out.field.trans p.field,out.val.trans p.val,out.res.trans p.res⟩
  have low:49≤bank n R:=by unfold bank;omega
  obtain ⟨y,r₂,m,w⟩:=correctionRun sc u ((fr.same _ (by decide) (by decide) (by omega)).trans size)
    ((fr.same _ (by decide) (by decide) (by omega)).trans ptr)
    ((fr.same _ (by decide) (by decide) (by omega)).trans pick) small lo
  refine ⟨y,((r₀.seq r₁).seq r₂).mono (by omega),
    ⟨fun i a b c=>(m.same i a b c).trans (fr.same i a b c),
      m.field.trans fr.field,m.val.trans fr.val,m.res.trans fr.res⟩,?_⟩
  intro i hi
  rw [w i hi,out.output i hi,shade,nextBit,p.same (slot _ i) (by unfold slot;omega)
    (by unfold slot;omega),p.same (S+i) (by omega) (by omega),p.same (bank n R+i) (by omega) (by omega)]
  by_cases eq:i=l <;> simp [eq]

#print axioms correctionRun
#print axioms tintRun
end PortEpoch.Physical.Recut
