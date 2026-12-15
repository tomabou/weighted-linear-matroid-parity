import WordAuditBindWorld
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

open WordRAM.FieldCPU.Repair.Reseat (At)
open WordRAM.Native.Low32.Salary.Roster.Journal.Meter
variable {Y:File b} {limit:Nat}
local notation "num₀" => WordRAM.Native.Virtual.Feed.rows s₀ N
local notation "vv" => vector V L₀ R₀
local notation "mm" => prices M L₀ R₀

theorem carousel
    (loc:At pc (Carousel.tape pc h 4) prog) (pos:β.pc.val=pc)
    (ready:ReadyClock sc u₀ x)
    (a:Prepared δ α h D N)
    (b₀:Given α H D N x.line A.name)
    (p:Result α β D N s₀ x.line A.name)
    (wide:40<h) (low:h+5≤D) (dlo:3*N≤D)
    (hdr:OnHeader δ X D N) (d:Pane.Directory b limit D N X x.line A.name)
    (sz:(task x).xs.length≤6*grand u₀)
    (atlas:Atlas δ D N (grand u₀)) (ar:Archive δ h D N (grand u₀))
    (cap:Small b (D+103*N))
    (old:Large.receipt sc u₀ x δ mapping (num₀) (vv) (mm))
    (book:Quoted sc u₀ x A H₀ mapping m t₀ w K s₀ N V M L₀ R₀)
    (state:Virtual.StateOf H V M m t₀ w K L₀ R₀ (num₀))
    (still:Deck.Still H U)
    (base:Arena.Low β n) (lit:Address.static (erase prog)≤n)
    (sm:Small b (Carousel.nextPc pc h 4))
    (mass:Small b (n+Carousel.credit x t₀ w (grand u₀) N 4)):
    ∃τ Y j,Run C I prog ⟨β,U⟩ (.step ⟨τ,Y⟩) j ∧ j≤Carousel.credit x t₀ w (grand u₀) N 4 ∧
      τ.pc.val=Carousel.nextPc pc h 4 ∧ Carousel.Partial β τ x A.name h D N (grand u₀) s₀ 4 ∧
      Scratch.Washed U Y ∧ Large.receipt sc u₀ x τ mapping (num₀) (vv) (mm) ∧
      (∀i<N,index τ (D+57*N+2*i+1)=s₀+i) ∧
      Virtual.StateOf Y V M m t₀ w K L₀ R₀ (num₀) ∧ GridFrame h D N β τ:=by
  obtain ⟨card,vac,view,mat,tag⟩:=world a b₀ p wide low dlo hdr d sz atlas ar cap
  have key:=stamp a p wide low cap old
  have v:=store still state
  obtain ⟨τ,Y,j,path,cost,pc₁,t,z⟩:=Carousel.sweep (C:=C) (I:=I) loc pos ready card vac
    view mat cap rfl dlo sz tag book v base lit (by decide) sm mass
  refine ⟨τ,Y,j,path,cost,pc₁,t,z,key.keep (cap.down (by omega)) ?_,?_,z.stateOf v
    (cap.down (by omega)),⟨?_,t.data,t.out⟩⟩
  · intro i s l u
    exact t.frame i s (by unfold Carousel.farOut Carousel.reserve;omega)
  · intro i l
    exact (t.frame _ (cap.down (by omega)) (by unfold Carousel.farOut Carousel.reserve;omega)).trans (p.slots _ l).2
  intro i s k
  exact t.frame i s (by unfold Carousel.farOut Carousel.reserve;unfold Kept protectedAt at k;omega)

#print axioms carousel
end WordAudit.Clock.Bind
