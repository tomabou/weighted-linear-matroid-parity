import WordClockCalendarFrame
import WordClockCalendarGram
namespace WordAudit.Clock.Bind
open WordRAM WordRAM.Native WordRAM.FieldCPU WordRAM.Ordinary
open Lean.Grind ParityCode ForestLine.Executable PortChart.Exit PortChart.Exit.RoundState.Rotor
open RollCode (Tape pack)
open Repair.Reseat (sameAxis notClock)
open StencilPort (header)
open WordAudit.Foreign.Weave (Surface)
open Low32 Low32.Salary.Roster.Journal.Meter
open PortController (grand)
open PortBill (physical)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6200
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {X Y:Tape F} {u:Input F P} {D N n m top b f w p q z:Nat}
  {C:Codec F f} {name A G:Nat→Nat} {tab:TensorBlocks.Table}
  {S:FiveStore.Store F} {B:Ctrl F P} {σ:State b f}
  {x:Sheet F P} {sc:Scalars P} {L:PortLedger.Record}
  {H Z:Mem b}

/-- The downstream interface is stated for the sender chart.
The numerical field model is the already-swept one. -/
theorem afterClock (legal:u.Legal) (ready:Ready sc u x) (track:Tracked u x L)
    (num:N=physical u.n) (shape:D=header tab+8+3*N)
    (fit:top≤N) (field:WordField.Model x.pre.line name top S)
    (alloc:∀i∈x.line.desk.shelf.axes,name i<N)
    (d:Pane.Directory b n D N X x.line name) (seal₀:Seal.kept D N u X)
    (hi:z≤X.ix (header tab+1))
    (surface:Surface H N x name) (s:Supply H N x A G)
    (fixed:∀p i j,Small b p→Small b i→Small b j→notClock p i j→
      get Z .gram p i j=get H .gram p i j)
    (buf:StencilRelink.Buffer tab S N w D Y)
    (eq:Ordinary.lower b C (pack B Y q)=σ)
    (same:sameAxis X Y D N) (cap:Small b m) (inc:n≤m)
    (prior:Tape F) (pc:Nat):
    σ.out=(Ordinary.lower b C (pack B prior pc)).out ∧
    z≤Y.ix (header tab+1) ∧ Y.ix 1=N ∧ Y.ix (header tab+5)+N=D ∧ Y.ix (header tab)=N ∧
    Seal.kept D N u Y ∧ Surface Z N x name ∧ Supply Z N x A G ∧
    Pane.Directory b m D N Y x.line name ∧ WordField.Model x.pre.line name top S ∧ top≤N:=by
  obtain ⟨pos,wide,_⟩:=WordAudit.sizes legal
  have lo:=d.hi
  have u₀:Small b 66:=cap.down (by omega)
  have u₁:Small b N:=cap.down (by omega)
  have sz:x.line.desk.shelf.axes.length≤N:=by
    obtain ⟨_,a₀⟩ := track
    have cnt:x.line.desk.shelf.axes.length≤6*grand u:=(ready.state.bounded a₀).2
    omega
  obtain ⟨root,reg,ptr,dim,kept⟩:=roomAfter same shape buf seal₀
  obtain ⟨v₁,v₂⟩:=stableSlots u₀ u₁ fixed ready surface s
  exact ⟨dry (X:=prior) eq pc,hi.trans_eq root.symm,reg,ptr,dim,kept,v₁,v₂,
    dirAfter same d s.room alloc sz inc cap,field,fit⟩

#print axioms afterClock
end WordAudit.Clock.Bind
