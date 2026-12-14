import BoardChronicleTape
import PortDeepAwakeToll
import BoardChronicleAwakeBill
import PortEpochSelectHooks
import PortChartGaugeYardGate
import PortArmSwept

namespace PortEpoch.Later
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical Word
open PortChart.Exit
open PortBill (physical)
open ForestLine.Executable (Desk)
open TensorBlocks (Table)
open PortRoster (Roster)
open PortPivot (Bid)
open PortPrefix (Book)
open FiveStore (Store)
open PortChart.Exit.RoundState.Rotor (Sheet Ready)
open PortChart.Exit.SignedSweep (populateVia populatedVia Flags)
open PortChart.Exit.Sweeper (Realized)
open PortOwnerView (View)
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {V : Book F P} {t : Table} {x : Ctrl F P}


open PortChart.Exit.SignedSweep (ring ringFee Pulse)
open PortChart.Exit.RoundState.Rotor (Tracked)
open PortOuterDebit (put)
open BoardCalendar (Sample Log)
open ParityGuard (Closed)
open ParityPrice (Lex)
open PortChart.Exit.Reopen (bud)
variable {y z : Ctrl F P} {δ : Lex P} {e : Store F} {D : Job F P}
  {d : PortLedger.Record} {g : Awake t sc u V x}

open StencilPort (header)
open PortChart.Exit.SignedSweep (Observed runView)
open PortCue (sweptBook)
open PortOwnerView (reshape)
variable {label : Nat→Nat}

open PortChart.Exit.Chronicle (Cash Tail Journal)
open PortPrefix (Extends size diff spent)
open RoundState.Rotor (Debit)
variable {l:Log F P} {pts:List (Sample F P)}


open Selection (Owned Index)
open PortOwnerView (Fence Cached)
open PortGauge.Reroll (control controlEq)
open PortGauge.Trim.Yard (roof fence gap endBox facts vault)
open PortGauge.Trim.Yard.Files (zeroCell priceAt)
open PortEpoch.Physical.Reader.Clean (Available stripe Dense)
open PortFreshBank (Stored Loaded)
variable {xs:List Nat}

open PortBill (cost rent)
open PortResidual (tariff)
open PortDispatchLedger (kernel)
open PortDispatchSteps (total)
open RollKernel (Recipe)
open FiveBound (width)
open Selection (margin)
variable {K fuel deg n extra : Nat} {a : Recipe .rect (2*K) (4*K+1)}

def quietThreshold (a : Recipe .rect (2*K) (4*K+1)) (extra:Nat) :=
  total a (threshold a extra) + margin a.tab

theorem AwakeToll.firstPay (q:AwakeToll g y z e δ) (l:Log F P)
    (a:Recipe .rect (2*K) (4*K+1)) (extra:Nat) (same:t=a.tab) :
    margin t*(physical u.n*width u.n) + (tollFee t u.n g.X + (1320*physical u.n+92) + 3) ≤
      quietThreshold a extra * cost (diff (spent u.n (q.post l)) (spent u.n V))
        (rent u.n (kernel a u.n)) := by
  have pay:=q.funded (a:=a) (extra:=extra) l (Nat.le_refl _) 0 same
  rw [tariff,PortFuel.scale,PortAdaptive.factor,Nat.pow_zero,Nat.mul_one] at pay
  have amount: Extends V (q.post l) := by
    have base:=(PortCue.grows V (SignedSweep.calls u g.X.line)).1
    have step:=(PortOuterDebit.more (sweptBook u g.X.line V) (q.timer l).shot).1
    exact ⟨base.same.trans step.same,base.edits.trans step.edits,base.reads.trans step.reads,
      base.outer.trans step.outer,base.inner.trans step.inner⟩
  have rise:V.log.outer.length<(q.post l).log.outer.length:=by
    change _ < (V.log.outer++[(q.timer l).shot.task]).length
    simp
  have big:physical u.n≤(diff (spent u.n (q.post l)) (spent u.n V)).scan :=
    PortEpoch.Physical.Door.enrich (n:=u.n) (i:=0) amount amount.reads.length_le rise
  have ctl:physical u.n*width u.n≤cost (diff (spent u.n (q.post l)) (spent u.n V))
      (rent u.n (kernel a u.n)) := by
    have high:=Nat.mul_le_mul_right (width u.n) big
    simp only [cost,PhaseMachine.Bill.price,rent];omega
  have head:=Nat.mul_le_mul_left (margin t) ctl
  have pos:=g.file.bank.space.nonzero
  unfold quietThreshold
  rw [Nat.add_mul,←same]
  omega

theorem AwakeToll.totalPay (q:AwakeToll g y z e δ) (l:Log F P)
    (a:Recipe .rect (2*K) (4*K+1)) (extra deg:Nat) (same:t=a.tab)
    (room:quietThreshold a extra≤total a fuel) :
    margin t*(physical u.n*width u.n) + (tollFee t u.n g.X + (1320*physical u.n+92) + 3) ≤
      cost (diff (spent u.n (q.post l)) (spent u.n V)) (tariff a fuel deg u.n) := by
  rw [tariff,PortFuel.scale]
  exact Nat.le_trans (q.firstPay l a extra same) (Nat.mul_le_mul_right _
    (Nat.le_trans room (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))))

namespace Selection

/-- Physical pre-clock sweep, actual chronological query, and exposed H update. -/
def quietCode (t:Table) := (tollCmd t ;;ₚ PortDeep.program t) ;;ₚ block [.lit 10 0]

theorem withFlag {R n:Nat} (p:PortDeep.Frame y z R n) (pc:Nat) :
    PortDeep.Frame y (jump (setI z 10 0) pc) R n :=
  ⟨fun _ h=>(set_ne _ _ (by omega)).trans (p.ix _ h),p.field,p.res,p.val⟩

theorem quietRun (D:Job F P) (g:Awake t D.sc D.u V x)
    (wide:128≤header t) (act:Tracked D.u g.X d)
    (no:g.X.line.desk.meet=none) (dorm:g.X.line.desk.discover=none)
    (active:0<g.X.debt D.u) (entries:PortDeep.Exact D.u.n g.R x g.X.line.desk g.X.book) :
    ∃y z e δ m,AwakeToll g y z e δ ∧ Runs D.sc D.u (quietCode t) x (setI m 10 0)
       (tollFee t D.u.n g.X+(1320*physical D.u.n+92)+1) ∧
      PortDeep.Frame y m g.R D.u.n ∧
      PortDeep.Exact D.u.n g.R m (g.X.pre.shift δ).line.desk (g.X.pre.shift δ).book := by
  have closed:=g.ready.state.mounted.st.armed.ready.live.closed no dorm
  obtain ⟨y,z,e,δ,a,h⟩:=Awake.toll D g wide act closed active
  obtain ⟨m,b,fr,acc⟩:=PortDeep.tollAwakeRun h entries
  have run:Runs D.sc D.u (block [.lit 10 0]) m (setI m 10 0) 1:=straight D.sc D.u m _
  exact ⟨y,z,e,δ,m,h,(a.seq b).seq run,fr,acc⟩

#print axioms AwakeToll.totalPay
#print axioms quietRun
end Selection
end PortEpoch.Later

