import WordAuditBindLaunch
import WordClockAtlas
import WordClockTemplateAll
namespace WordAudit.Clock.Bind
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6500
variable {b f pc n D N i j k:Nat} {s t u:Slots}
    {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {prog:List Code} {σ τ υ:State b f} {H:File b}


open WordRAM.Native.Low32
open WordBootAuxCPU (atPC)
open Lean.Grind ForestLine.Executable ParityCode
variable {h:Nat} {P:Type} [IntModule P] [LE P] [DecidableLE P] {r:Frontline F P}
  {U:File b} {δ α β:State b f} {name:Nat→Nat} 


open Agenda (shift)
open WordRAM.Native.Low32.Deck (Given Result Colors)
open Pane (address)
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]



variable {m:Nat}

open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Vacant)
open WordClockMin (task)
open Agenda Agenda.Shelf
open RollCode (Tape)
open PortChart.Exit PortChart.Exit.RoundState.Rotor
variable {X:Tape F} {x:Sheet F P} {g:Nat}

theorem afterDeck (a:Prepared δ α h D N)
    (b₀:Given α H D N x.line name)
    (p:Result α β D N (Agenda.shift D N) x.line name)
    (wide:40<h) (low:h+5≤D) (dlo:3*N≤D)
    (hdr:OnHeader δ X D N) (d:Pane.Directory b n D N X x.line name)
    (sz:(task x).xs.length≤N)
    (atlas:Atlas δ D N g):
    Card β D N (Agenda.shift D N) x name ∧ Vacant β x name D N ∧ Atlas β D N g ∧
      index β 20=Agenda.shift D N+N ∧ index β 2=0 ∧
      (∀i,Small b i→(i<2 ∨ (40<i ∧ i<D+11*N) ∨ D+60*N≤i)→index β i=index δ i):=by
  have cap:=b₀.extent
  have ptr:OnHeader α X D N:=fun i l u=>(a.row i l u).trans (hdr i l u)
  have pulse:=atlas.okay
  have room:=atlas.small
  have l:=separate D N dlo
  refine ⟨fromDeck p b₀ d ptr sz (by omega),?_,atlas.keep ?_,p.final.tag,
    (p.same _ (cap.down (by omega)) (by unfold Deck.Clear Deck.away;omega)).trans a.zero,?_⟩
  · intro i m f
    exact (p.absent i m f).2.trans (b₀.absent _ m f)
  · intro j a₁ a₂
    have l:=Shelf.small g pulse
    unfold Shelf.links at a₂
    unfold Shelf.cells at a₁ a₂
    have q:=cap.down (show j≤D+60*N by omega)
    exact (p.same _ q (by unfold Deck.Clear Deck.away;omega)).trans (a.high j q (by omega))
  intro i q e
  refine (p.same _ q (by unfold Deck.Clear Deck.away;omega)).trans ?_
  by_cases z:i<2
  · exact a.protect _ q (.inl z)
  exact a.high i q (by omega)

#print axioms afterDeck
end WordAudit.Clock.Bind
