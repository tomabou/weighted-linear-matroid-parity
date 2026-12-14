import BoardChronicleUnary
import PortChartSweepMachine
namespace PortUnary
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortChart.Exit (Station Books)
open PortChart.Exit.Chronicle (cue command thin singleBook Active Priced Action Cash Journal)
open PortChart.Exit.Sweeper (Cue Realized Within)
open PortChart.Exit.Sweeper.Driver (fork tag selected shut shutHold)
open PortBill (physical lines)
open FiveBound (width)
open PortScanArena (lift liftRun)
open PortPivotBook (held)
open PortPrefix (size Extends)
open PortEpoch (Account)
open PortClip (Live Returned)
open TensorBlocks (Table)
open FiveStore (Store)
open ForestLine.Executable (Frontline)
open BoardCalendar (Sample)
set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc:Scalars P} {t:Table} {x y:Ctrl F P} {a b i j:Nat}
  {s:Frontline F P} {w:Books P} {e:Cue} {old post:Store F}
  {V:PortPrefix.Book F P} {rank rem:Nat} {d d':PortLedger.Record} {label:Nat→Nat}
  {pts:List (Sample F P)}
local notation "op" => cue s.desk (command s i j)
local notation "next" => s.fuseAt i j a b
local notation "future" => singleBook V s i j

def code (t:Table) := lift (PortChart.Exit.Sweeper.Driver.fork t)
def fee (t:Table) (n:Nat) := StencilShearOne.fee t (width n)+5

structure Prepared (x:Ctrl F P) (e:Cue) : Prop where
  labels : StencilShearScalar.Labels (tape x) e.donor e.stem e.target
  rev : x.index 18=tag e
  one : x.index 19=1

theorem execute (sc:Scalars P) (buf:Live t u old x) (inp:Prepared x e)
    (valid:e.Legal (physical u.n)) (move:FiveStore.step old (e.code F)=some post) :
    ∃ y,Runs sc u (code t) x y (fee t u.n) ∧ Returned t u post x y := by
  obtain ⟨z,p,after,frame,_⟩:=StencilShearOne.run (col:=e.column)
    buf (PortDispatch.capacity _) inp.labels valid.1 valid.2.1 valid.2.2 move
  obtain ⟨finish,q⟩:=StencilShearOne.low after (shutHold z)
  have sel:=selected (x:=tape x) (e:=e) inp.rev inp.one p
  exact ⟨_,liftRun sc u sel,finish,frame.trans q,rfl,rfl⟩

theorem single (prior:Cash u d rank V) (jrn:Journal sc u V pts) (decrease:rem<rank)
    (price:Priced s w (w.fuse s i j a b) d d')
    (hit:s.desk.meet=some (i,j)) (same:s.desk.ancestorAt i=s.desk.ancestorAt j)
    (un:command s i j≠.fuse) (ready:Active u (next) (w.fuse s i j a b) d' label)
    (h:Station sc u s w) (legal:u.Legal) (store:held u.n V old)
    (base:Realized s old) (space:Within (physical u.n) s)
    (buf:Live t u old x) (inp:Prepared x (op)) :
    ∃ y post,Runs sc u (code t) x y (fee t u.n) ∧ Returned t u post x y ∧
      FiveStoreBudget.tick (width u.n) old ((op).code F)=some (post,0) ∧
      FiveStore.width post=FiveStore.width old ∧ held u.n (future) post ∧ Realized (next) post ∧
      Cash u d' rem (future) ∧ Journal sc u (future) pts ∧ Account u.n (future) ∧
      Extends V (future) ∧ size V<size (future) ∧
      FiveStoreBudget.adds (future).log.edits≤111*lines u.m u.n+4 := by
  obtain ⟨ok,post,change,tail⟩:=prior.single jrn decrease price hit same un ready h legal
    store buf.small base space
  obtain ⟨y,p,b⟩:=execute sc buf inp ok change
  exact ⟨y,post,p,b,tail⟩
#print axioms single
end PortUnary
