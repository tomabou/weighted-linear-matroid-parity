import WordAuditBindInitial
import WordAuditBindLit
import WordAuditCampus
import WordFieldDeckLaunch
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


open Salary.Roster.Journal.Meter (Supply)
open Salary.Roster.Journal.Meter.Large (Exact)
open Deck (Colors Given)
open Probe (index)
variable {σ τ δ:State b f} {A D₀':Nat→Nat}

theorem colors (d:Surface H.main N x name)
    (s:Supply H.main N x A D₀') (eq:Exact H J σ τ N B)
    (trail:Pass sc u x.book x.line (Sweeper.order x.line) x.pre.line)
    (small:Small b 66):
    ∀i∈x.pre.line.desk.shelf.axes,Colors (litFile J).main x.pre.line i (name i):=by
  intro i m
  rw [trail.structural.2.2.2.1] at m
  obtain ⟨f,data,uses⟩:=s.view
  have v:=data i (s.room i m)
  rw [uses i m] at v
  refine ⟨(eq.pages 8 (small.down (by decide)) (by decide) 12 (small.down (by decide))
    (.inr (by decide)) _).trans (d.ledger.view i m).inv,?_,?_⟩
  · rw [trail.structural.1]
    exact (eq.pages 8 (small.down (by decide)) (by decide) 15 (small.down (by decide))
      (.inr (by decide)) _).trans v.1
  rw [trail.structural.1]
  exact (eq.pages 8 (small.down (by decide)) (by decide) 16 (small.down (by decide))
    (.inr (by decide)) _).trans v.2.2

theorem givenAt
    (p:Pane.Directory b n D N X t name) (sz:Small b (D+60*N))
    (on:OnHeader δ X D N) (lim:∀i∈t.desk.shelf.axes,name i<N)
    (lit:∀i∈t.desk.shelf.axes,Colors H.main t i (name i)):
    Given δ H D N t name:=by
  refine ⟨Nat.le_trans (by decide) p.lo,sz,lim,?_,?_⟩
  · intro i m
    have:=lim i m
    rw [on _ (by unfold Pane.address;omega) (by unfold Pane.address;omega),
      on _ (by unfold Pane.address;omega) (by unfold Pane.address;omega)]
    exact ⟨lit i m,(p.hdr i m).row,(p.hdr i m).label⟩
  intro i m miss
  exact (on _ (by unfold Pane.address;omega) (by unfold Pane.address;omega)).trans (p.absent _ m miss)

#print axioms colors
#print axioms givenAt
end WordAudit.Clock.Bind
