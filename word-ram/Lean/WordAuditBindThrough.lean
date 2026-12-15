import WordAuditBindPlace
import WordAuditBindKeyed
namespace WordAudit.Clock.Bind
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
set_option maxHeartbeats 3500000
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


open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Grid)

open StencilPort (header)
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (imageAt backPc)
variable {tab:TensorBlocks.Table}


open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Continued wiredKey)
open PortBill (physical)

def due (x:Sheet F P) (r w g N:Nat):=
   enterCost N+gridBill x r w g N+
     (WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder.tariff N+closeBill N)
local notation "sz₁" => physical (Input.n u₀)
local notation "sh₁" => Agenda.shift D sz₁
local notation "num₁" => WordRAM.Native.Virtual.Feed.rows sh₁ sz₁
local notation "head₁" => header tab

theorem through
    (L:Placement b tab pc prog) (pos:δ.pc.val=pc)
    (ready:ReadyClock sc u₀ x)
    (legal:u₀.Legal) (cuts:x.book.cs.length≤2*grand u₀)
    (low:head₁+5≤D) (dlo:3*sz₁≤D)
    (hdr:OnHeader δ X D sz₁) (d:Pane.Directory b limit D sz₁ X x.line A.name)
    (g₀:Given δ H D sz₁ x.line A.name) (co:Const H.env)
    (atlas:Atlas δ D sz₁ (grand u₀)) (ar:Archive δ head₁ D sz₁ (grand u₀))
    (cap:Small b (D+103*sz₁))
    (old:Large.receipt sc u₀ x δ mapping (num₁) (vv) (mm))
    (book:Quoted sc u₀ x A H₀ mapping m t₀ w K sh₁ sz₁ V M L₀ R₀)
    (state:Virtual.StateOf H V M m t₀ w K L₀ R₀ (num₁))
    (hit:atReg H.env .hit m)
    (base:Arena.Low δ n) (lit:Address.static (erase prog)≤n)
    (mass:Small b (n+due x t₀ w (grand u₀) sz₁)):
    ∃τ υ Y α β j,Run C I prog ⟨δ,H⟩ (.step ⟨υ,Y⟩) j ∧ j≤due x t₀ w (grand u₀) sz₁ ∧
      υ.pc.val=outputPc tab pc ∧
      Continued sc u₀ x mapping (num₁) (vv) (mm) A.name D υ ∧
      Large.receipt sc u₀ x υ mapping (num₁) (vv) (mm) ∧
      Virtual.StateOf Y V M m t₀ w K L₀ R₀ (num₁) ∧ atReg Y.env .hit m ∧
      Pre head₁ D sz₁ α β δ τ ∧ Closed τ υ δ α D sz₁ ∧
      OnHeader α X D sz₁ ∧ Arena.Low υ (n+j) ∧
      (∀i,Small b i→D+103*sz₁≤i→index υ i=index δ i) ∧
      ∃U,Deck.Still H U ∧ Scratch.Washed U Y:=by
  have wide:40<head₁:=by unfold header RollRowRoute.fence RollRowRoute.bank;omega
  have sz:(task x).xs.length≤6*grand u₀:=by
    have ax:=PortChart.Exit.RoundState.countAxes ready.1.state.mounted.st ready.1.state.even
    change (task x).xs.length=2*(grand u₀+x.book.cs.length) at ax
    omega
  unfold due at mass
  obtain ⟨α,β,U,j,path,cost,pcs,a,g,p,st⟩:=WordAudit.Clock.Bind.launch (C:=C) (I:=I)
    L.openAt L.deck pos (fun _=>base _) (mass.down (by unfold enterCost;omega))
    wide low dlo ar.base ar.num g₀ co
  obtain ⟨σ,Y,k,r₂,b₂,pc₂,t,vac,washed,stamp',reg,past,z,loc,num,range⟩:=fillGrid (C:=C) (I:=I)
    L.slots L.slotsCap L.lanes pcs ready a g p wide low dlo hdr d sz atlas ar cap old book
    state st (Arena.bound base lit path) (Nat.le_trans lit (Nat.le_add_right _ j)) L.lanesCap
    (mass.down (by omega))
  obtain ⟨τ,υ,m₀,r₃,f₃,pc₃,ok,key,prev,last,small⟩:=wiredKey (C:=C) (I:=I) (H:=Y) legal ready cuts book
    t vac z low loc num L.wire L.wireCap pc₂ range (Nat.le_trans lit (by omega))
    (mass.down (by omega)) L.endAt L.close g p stamp' past
  refine ⟨τ,υ,Y,α,β,_,(path.append r₂).append r₃,Nat.add_le_add (Nat.add_le_add cost b₂) f₃,
    pc₃,ok,key,reg,?_,prev,last,fun i l u=>(a.row i l u).trans (hdr _ l u),?_,?_,U,st,washed⟩
  · unfold atReg
    rw [washed.env _ (by decide) (by decide) (by decide) (by decide) (by decide),st.regs _ (by decide)]
    exact hit
  · simpa only [Nat.add_assoc] using small
  intro i sm hi
  exact (last.keep i sm (by unfold Deck.away;omega) (by unfold WordAudit.Clock.Bind.low;omega)
    (by omega)).trans (prev.frame _ sm (by unfold protectedAt;omega))
#print axioms through
end WordAudit.Clock.Bind
