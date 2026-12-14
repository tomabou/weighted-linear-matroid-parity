import PortCueControllerFee
import PortRoleFusePC

/-! Place the fold and its repair in one native code site. This
charges frame/descriptor overhead to the creation, and the physical
grafts to the very same compressed edit book used by the returned
Circuit. No second jump is required between the fold and repair. -/
namespace PortCue
open Lean.Grind ParityCode ParityPrice ParityRectRun ParityMachine
open PortBill (physical cost)
open PortPrefix (Book Certified Extends size spent diff)
open PortClip (normalFee whole)
open PortPulseRetire (retired)
open PortChart (Cmd Runs)
open PortChart.Exit.Sweeper.Driver (price)
open RollKernel (Recipe)
open PortTracked (front back body)
open PortNativePC (install beginAt segment)

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {k c b γ : Nat} {ds : List Nat} {v z : Book F P} {op : FiveStore.Op F}
  {u : Input F P} {sc : Scalars P} {x y z' : Ctrl F P}

theorem extendsTrans {a b c : Book F P} (p : Extends a b) (q : Extends b c) : Extends a c :=
  ⟨p.same.trans q.same,p.edits.trans q.edits,p.reads.trans q.reads,
    p.outer.trans q.outer,p.inner.trans q.inner⟩

theorem sizeNondec {a b : Book F P} (p : Extends a b) : size a≤size b :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add p.edits.length_le p.reads.length_le)
    p.outer.length_le) p.inner.length_le

def nativeSite (a : Recipe .rect (2*k) (4*k+1)) (seed : Cmd)
    (left : Program) (done : Nat) (right : Program) (scrub : Cmd) :=
  install a seed left (PortRole.press a ;;ₚ scrub) done right

theorem nativeRepair (a : Recipe .rect (2*k) (4*k+1)) (seed scrub : Cmd)
    (reject ret done : Nat) (left right gap tail : Program)
    (old : Certified u.m u.n v)
    (mid : Certified u.m u.n (retired (PortClip.append v op b) ds γ))
    (new : Certified u.m u.n z)
    (more : Extends (retired (PortClip.append v op b) ds γ) z)
    (pc : x.pc=beginAt a seed left)
    (press : Runs sc u (PortRole.press a) x y
      (1084*physical u.n+212+whole a u.n ds.length (normalFee a u.n b) γ))
    (writeCount : Nat)
    (repair : Runs sc u scrub y z' (2048*physical u.n+price a.tab (FiveBound.width u.n) writeCount))
    (one : FiveStoreBudget.credit op=1) (hn : 0<u.n) (hc : minimum a≤c) (deg : Nat)
    (payRepair : writeCount=0 ∨ price a.tab (FiveBound.width u.n) writeCount≤
      cost (diff (spent u.n z) (spent u.n (retired (PortClip.append v op b) ds γ)))
        (PortResidual.tariff a c deg u.n))
    {post : Ctrl F P→Prop} (out : post (jump z' done)) :
    let program := nativeSite a seed left done right scrub
    size v<size z ∧ PortNative.Step a ret (front a seed reject program)
      (back a seed reject ret program gap tail) sc u c deg v z
      (diff (spent u.n z) (spent u.n v)) x post := by
  intro program
  obtain ⟨n,replay,cap⟩ := segment a seed reject ret done left right gap tail (press.seq repair) pc
  have budget := bothPay a hn hc deg one old mid new more writeCount payRepair
  have ⟨ext,grow⟩ := PortClip.composite v op ds b γ
  refine ⟨Nat.lt_of_lt_of_le grow (sizeNondec more),.embedded new (extendsTrans ext more)
    replay (Nat.le_trans cap budget) out⟩

#print axioms nativeRepair
end PortCue
