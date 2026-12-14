import PortEpochHistory
import BoardEscortsEvent
import BoardDoubleSteps
import PortChartRackRoots
import PortChartContactRoots
import PortChartSweepWeather
import PortChartSweepCabinet
import PortLibraryRead
namespace PortEpoch
open Lean.Grind ParityCode ParityPrice ParityMachine
open ForestLine.Executable PortChart PortChart.Exit
open PortChart.Exit.Reopen PortChart.Exit.Reopen.Gauge PortChart.Exit.Reopen.Gauge.Mixed
open PortAtlas (Cycle)
open PortChart.Exit.Sweeper (Pass Clear sweep order)
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {D : Job F P} {s z : Frontline F P} {w : Books P}
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {b c : Cycle F P}
  {i j k t r : Nat}


/-- First-epoch semantic evidence indexed by the same line and price table
as the physical steps. The hidden records are proof annotations, never a
second run of the reference sweeper. -/
structure Charts (D:Job F P) (s:Frontline F P) (w:Books P)
    (routes:Nat→List Nat) (storage:Nat→Nat→List Nat) : Prop where
  roots : Roots D.sc D.u s
  folios : Folios D.sc D.u s w routes
  both : Double s.desk.shelf w
  prior : Archive D.u s w routes storage
  escorts : Escorts w routes
  cab : Cabinet s w
  season : Season s w
  basis : s.desk.shelf.B=(PortPivot.phase2 D.u D.d).B

def Complete (D:Job F P) (b:Cycle F P) := ∃routes storage,Charts D b.line b.purse routes storage

theorem Charts.diary (h:Charts D s w routes storage) (st:Station D.sc D.u s w) :
    SignedDiary D.u s w (indexWords s w storage) :=
  ⟨h.cab,h.season,h.prior.main.read st.escrow.toNetwork st.ports⟩

theorem Complete.exact (h:Complete D b) (st:Station D.sc D.u b.line b.purse) :
    ∃ routes storage,Charts D b.line b.purse routes storage ∧
      History D b (indexWords b.line b.purse storage) routes := by
  obtain ⟨r,q,w⟩:=h
  exact ⟨r,q,w,w.diary st,w.roots,w.folios,w.basis⟩

theorem Complete.history (h:Complete D b) (st:Station D.sc D.u b.line b.purse) :
    ∃notes routes,History D b notes routes := by
  obtain ⟨r,q,_,g⟩:=h.exact st
  exact ⟨_,_,g⟩

theorem Charts.start (e:w.cs=[]) (r:Roots D.sc D.u s) (co:Corresponds D.u s.desk)
    (basis:s.desk.shelf.B=(PortPivot.phase2 D.u D.d).B) : Charts D s w routes storage := by
  have none (j:Nat) (m:j∈w.cs) : False:=by rw [e] at m;contradiction
  exact ⟨r,⟨co,fun _ m=>False.elim (none _ m),fun _ m=>False.elim (none _ m)⟩,
    fun _ m=>False.elim (none _ m),Archive.empty e,Escorts.empty e,Cabinet.empty e,
    fun _ m=>False.elim (none _ m),basis⟩

theorem Complete.retape (h:Complete D b) (line:c.line=b.line) (purse:c.purse=b.purse) :
    Complete D c := by
  unfold Complete
  rw [line,purse]
  exact h

theorem Complete.advance (h:Complete D b) (phase:OpenPhase D.sc D.u b.line b.purse)
    {δ:Lex P} (nn:0≤δ) : Complete D (b.advance δ) := by
  obtain ⟨r,q,g⟩:=h
  refine ⟨r,q,g.roots.clock ⟨phase.base,phase.free,phase.even⟩ δ,
    g.folios.clock phase.base phase.even g.cab δ,g.both,g.prior.clock phase.base δ,
    g.escorts.tick b.line δ,g.cab.shift δ,?_,g.basis⟩
  change Season (b.line.shift δ) (b.purse.tick b.desk b.line.mark δ)
  by_cases zero:δ=0
  · rw [zero,PortPriorityWitness.shiftZero,PortStrips.zeroBook]
    exact g.season
  exact Season.fromPaid (g.season.shifted phase.base phase.forward (by grind only))

theorem Complete.awake (h:Complete D b) (phase:OpenPhase D.sc D.u b.line b.purse)
    (dis:b.desk.discover=some (i,j)) : Complete D (b.wake i j) := by
  obtain ⟨r,q,g⟩:=h
  have v:=phase.base.armed.ready.live
  obtain ⟨_,_,idle,_,edge⟩:=v.discovered dis
  have m:=(Shelf.places v.sparse edge).2
  exact ⟨r,q,g.roots.awake _ _,g.folios.awake _ _,g.both,g.prior.awake phase.base m idle _,
    g.escorts,⟨g.cab.top,g.cab.kept⟩,g.season.wake v m idle _,g.basis⟩


#print axioms Complete.awake
end PortEpoch
