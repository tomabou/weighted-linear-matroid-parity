import BoardEpochOrdinaryPC
import BoardEpochRenewed
namespace PortAtlasPC
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open TensorBlocks (Table)
open StencilPort (header)
open PortLaneColdLaunch (Init cursor middle)
open RollKernel (Recipe)
open PortRecordBank (Trees)
open PortScanTariff (packet)
open PortController (join step)
open PortTracked (body)
open PortBill (physical)
open ParityPrice (Lex)
open PortDiscoveryWake (Lit front land motion)
open PortPrimePC (Landed fee)
open PortAtlas (Cycle End charge core)
open PortClip (rootsFee)
open PortPrimePanel (landAt prefixAt place)
open PortZeroBill (log)
open PortNative (Interior)
open PortOrder (probe detect Observed)
open PortChart.PriceBank (program)
set_option maxHeartbeats 3400000
set_option maxRecDepth 7300
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {x y z : Ctrl F P} {t : Table} {trees : Trees} {D : Job F P} {price : Cmd}
  {prior : PortRosterBootPC.Ready t price D z} {k K i j : Nat} {δ : Lex P}

open PortOrderProgram (left entry)
open PortOrderPanel (lead resume)
open PortNativePC (beginAt)


open PortTracked (debit start)
open PortResidual (period)
variable {u : Input F P} {c C : Nat}

open PortPrefix (spent diff)
open PortResidual (tariff)
open PortDispatchLedger (kernel)

open PortArm.Stack (readFork)
open PortClip (ExchangeAt)
open ForestLine.Executable (Fork)
variable {b : Cycle F P} {same cross : Nat}


open PortChart.Exit (indexWords)
theorem Reached.history (h:Reached prior b y i j same cross) (charts:PortEpoch.Complete D b) :
    ∃notes routes,PortEpoch.History D b notes routes :=
  charts.history h.ready.actual.phase.base

theorem Reached.certified (h:Reached prior b y i j same cross) (charts:PortEpoch.Complete D b) :
    let net := h.ready.actual.session.armed.ready.live.family
    (y.pc=same ∧ y.index 18=1 ∧ b.desk.ancestorAt i=b.desk.ancestorAt j ∧
        Fork net i j (readFork b.desk.s.g.block y)) ∨
    (y.pc=cross ∧ y.index 18=0 ∧ b.desk.ancestorAt i≠b.desk.ancestorAt j ∧
        ExchangeAt D.u (z.index 2) y b.line b.purse ∧
        ∃notes routes storage, notes=indexWords b.line b.purse storage ∧
          PortEpoch.History D b notes routes ∧
          (PortEpoch.contact b notes i j).Renewal D.sc D.u routes storage ∧
          PortChart.Exit.Compact.Renewed D.sc D.u (PortEpoch.contact b notes i j) routes storage) := by
  intro net
  rcases h.alternatives with same|⟨pc,val,diff,exchange⟩
  · exact .inl same
  have phase:=h.ready.actual.phase
  obtain ⟨paths,stored,q,v⟩:=charts.exact phase.base
  have renewal:=v.diary.renewal ⟨phase.base,phase.free,phase.even⟩ v.roots v.folios
    q.both q.prior q.escorts h.hit diff
  exact .inr ⟨pc,val,diff,exchange,_,paths,stored,rfl,v,renewal,renewal.compact⟩

#print axioms Reached.certified
end PortAtlasPC
