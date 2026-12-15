import WordAuditBindInitial
import WordHighQuotes
namespace WordAudit.Clock.Bind
open Lean.Grind ParityCode ParityPrice ParityMachine ParityRectRun
open ForestLine.Executable PortChart.Exit
open WordRAM WordRAM.Native WordRAM.Native.Low32 WordRAM.Ordinary
open Sweeper (Visit Pass lane)
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f N D B n pc r i j k m d:Nat} {X:RollCode.Tape F} {ctrl:Ctrl F P} {H J:File b} {e:Expr}
  {h u₀:Mem b} {ρ:Env b}
  {C:Codec F f} {I:InputROM b f} {prog:List Native.Code}
  {u:Input F P} {sc:Scalars P} {s:Frontline F P} {w:Books P}
  {name:Nat→Nat} {xs ys zs path seen:List Nat}

open WordAudit.Foreign.Weave
open WordOrbit.Address (axes)
open PortChart.Exit.RoundState.Rotor
variable {x:Sheet F P}


open WordRelative
open WordRelative.Signed
open WordRelative.Source
open WordRAM.Native.Alarm (ReadyClock)
variable {tab:TensorBlocks.Table} {a:Ready sc u x} {y:Sheet F P}
  {D₀ E:PortLedger.Record} {bill:Bill} {z:Frontline F P} {t:Frontline F P}


open WordRAM.Native.Virtual.Feed (Quoted)
open WordRAM.Native.Alarm (raw admitted bankKey)
open WordAudit.Clock (quoteKey)
open WordClockMin (hgt o role)
variable {A:WordRAM.Native.Virtual.Feed.Map} {mapping:Coord→Option Nat} {K p:Nat} {V:Store} {M:Nat→Int} {L R:Nat→Nat}

theorem quoted (trail:Pass sc u x.book x.line (Sweeper.order x.line) x.pre.line)
    (h₀:Quoted sc u x A H mapping m r k K p N V M L R):
    Quoted sc u x.pre A H mapping m r k K p N V M L R:=by
  obtain ⟨same,_,_,xs,basis,_⟩:=trail.structural
  have rw₀ (lane side:Bool):Alarm.raw x.pre lane side=Alarm.raw x lane side:=by
    unfold Alarm.raw
    change x.pre.line.desk.shelf.axes.filter _=x.line.desk.shelf.axes.filter _
    rw [xs]
    congr 1
    funext i
    have g:(WordClockMin.task x.pre).g=(WordClockMin.task x).g:=by
      simp only [WordClockMin.task,Desk.task,same,WordAudit.Foreign.Weave.rows trail]
    unfold Alarm.admitted FiveScan.high role
    rw [g,same]
  refine ⟨?_,?_,⟨h₀.focus.live,?_⟩,h₀.origin,h₀.direct⟩
  · intro lane side
    have old:=h₀.equipped lane side
    refine ⟨old.table,?_,old.order,old.covers,old.size,old.room⟩
    intro i m₀
    rw [rw₀] at m₀
    unfold quoteKey bankKey hgt o
    rw [same]
    exact old.stored _ m₀
  · intro i z lane
    unfold role at z;rw [same] at z
    unfold WordAudit.Clock.Cuts.launch hgt o
    rw [same];exact h₀.sender _ z _
  unfold o;rw [same,basis];exact h₀.focus.value

#print axioms quoted
end WordAudit.Clock.Bind
