import WordClockCapFund
import WordAuditPairEvent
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

theorem cleared (en:Enabled tab sc u x) (step:Debit a D₀ y E bill) (ticks:bill.ticks=1):
    x.line.next=none ∧ x.line.desk.meet=none ∧ Pass sc u x.book x.line (Sweeper.order x.line) x.pre.line ∧
    ReadyClock sc u x.pre:=by
  have pre:=WordRelative.Signed.reached en.big en.even en.legal en.reached
  cases step.event with
  | edit | join | rise=>contradiction
  | pulse c trail _ _ =>
    obtain ⟨m,d⟩:=a.state.closedTests c
    exact ⟨by simp [Frontline.next,m,d],m,trail,a.before c,pre.sweep trail⟩
  | release c trail _ _ _ _ _ _ _ =>
    obtain ⟨m,d⟩:=a.state.closedTests c
    exact ⟨by simp [Frontline.next,m,d],m,trail,a.before c,pre.sweep trail⟩

theorem sweptDir (v:Pane.Directory b n D N X t name)
    (p:Pass sc u w t xs z):Pane.Directory b n D N X z name:=by
  have ax:=p.structural.2.2.2.1
  refine ⟨v.lo,v.hi,v.cap,?_,?_,?_,?_⟩
  · intro i m
    rw [ax] at m
    have h:=v.hdr _ m
    exact ⟨h.base,h.endAt,h.cap,by rw [p.structural.1];exact h.block,
      by rw [WordAudit.Foreign.Weave.rows p];exact h.row,h.label,h.limit⟩
  · intro i m neg
    apply v.absent _ m
    unfold Pane.live at neg ⊢;rw [ax] at neg;exact neg
  · rw [ax];exact v.ptr
  rw [ax];exact v.list

#print axioms cleared
#print axioms sweptDir
end WordAudit.Clock.Bind
