import WordAuditBindCard
import WordAuditBindFrame
import WordClockCarouselProof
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


open Agenda.Carousel
open WordRAM.FieldCPU
open WordRAM.Native.Alarm (ReadyClock)
open PortController (grand)
open ParityPrice
open Native.Virtual.Feed (Quoted rows)
open WordRAM.Native.Low32.Salary.Roster.Journal.Meter (Large.receipt)
open Native.Virtual (vector prices)
variable {V:Store} {M:Nat→Int} {K l t₀ w h₀:Nat} {L₀ R₀:Nat→Nat}
  {u₀:Input F P} {sc:Scalars P} {A:Virtual.Feed.Map} {mapping:Coord→Option Nat} {H₀:File b}
local notation "s₀" => Agenda.shift D N

structure Archive (δ:State b f) (h D N g:Nat):Prop where
  base:index δ (h+5)+N=D
  height:index δ h=N
  num:index δ 1=N
  scale:∃ z m,index δ (D+63*N)=z ∧ index δ (D+63*N+1)=z+m ∧ m≤N ∧ z+m+2*m=g

theorem world (a:Prepared δ α h D N)
    (b₀:Given α H D N x.line name)
    (p:Result α β D N s₀ x.line name)
    (wide:40<h) (low:h+5≤D) (dlo:3*N≤D)
    (hdr:OnHeader δ X D N) (d:Pane.Directory b n D N X x.line name)
    (sz:(task x).xs.length≤6*g)
    (atlas:Atlas δ D N g) (ar:Archive δ h D N g)
    (cap:Small b (D+103*N)):
    Card β D N s₀ x name ∧ Vacant β x name D N ∧ Atlas β D N g ∧
      Matrix (index β) h D N g s₀ ∧ index β 20=s₀+N:=by
  have pos:=atlas.okay
  have narrow:=atlas.small
  obtain ⟨card,vac,view,tag,z,keep⟩:=afterDeck a b₀ p wide low dlo hdr d (by omega) atlas
  refine ⟨card,vac,view,⟨by omega,by omega,by omega,?_,?_,?_,z,?_,pos,narrow,(separate D N dlo).2.1⟩,tag⟩
  · rw [keep _ (cap.down (by omega)) (by omega)];exact ar.base
  · rw [keep _ (cap.down (by omega)) (by omega)];exact ar.height
  · rw [keep _ (cap.down (by omega)) (by omega)];exact ar.num
  obtain ⟨u,v,f,s,w,l⟩:=ar.scale
  exact ⟨u,v,(keep _ (cap.down (by omega)) (by omega)).trans f,
    (keep _ (cap.down (by omega)) (by omega)).trans s,w,l⟩

theorem stamp (a:Prepared δ α h D N)
    (p:Result α β D N s₀ x.line name)
    (wide:40<h) (low:h+5≤D) (cap:Small b (D+103*N))
    (key:WordRAM.Native.Low32.Salary.Roster.Journal.Meter.Large.receipt sc u₀ x δ mapping m V M):
    WordRAM.Native.Low32.Salary.Roster.Journal.Meter.Large.receipt sc u₀ x β mapping m V M:=by
  refine key.keep (cap.down (by omega)) ?_
  intro i si l u
  exact (p.same _ si (by unfold Deck.Clear Deck.away;omega)).trans (a.ticket i l u)

theorem store (p:Deck.Still H U) (state:Virtual.StateOf H V M m t₀ w K L₀ R₀ l):
    Virtual.StateOf U V M m t₀ w K L₀ R₀ l:=by
  have br:=state.store.br
  have bw:=state.store.bw
  refine ⟨⟨?_,?_,?_,?_,state.store.norm,state.store.size⟩,?_,?_⟩
  · unfold atReg;rw [p.regs _ (by decide)];exact br
  · unfold atReg;rw [p.regs _ (by decide)];exact bw
  · rw [p.aux];exact state.store.aux
  · rw [p.main];exact state.store.main
  · rw [p.main];exact state.tags
  rw [p.aux];exact state.aux

#print axioms world
#print axioms stamp
#print axioms store
end WordAudit.Clock.Bind
