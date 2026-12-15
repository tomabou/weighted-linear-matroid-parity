import WordAuditBindDock
import WordAuditBindThrough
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


open RollCode (pack)
open StencilStartup (directory)
open WordRAM.FieldCPU.Repair.Reseat (Dock seedHeap)
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full (startAt)
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (berth)
open StencilRelink (Buffer)
open WordAudit.Clock.Cap (Engine)
variable {a:RollKernel.Recipe .rect (2*k) (4*k+1)}
 {B:Ctrl F P} {top p:Nat} {S:FiveStore.Store F}
local notation "sz₁" => physical (Input.n u₀)
local notation "D₁" => directory (RollKernel.Recipe.tab a) (Input.n u₀)
local notation "sh₁" => Agenda.shift D₁ sz₁
local notation "num₁" => WordRAM.Native.Virtual.Feed.rows sh₁ sz₁
local notation "head₁" => header (RollKernel.Recipe.tab a)
local notation "goal₁" => outputPc (RollKernel.Recipe.tab a) pc
local notation "rate₁" => due x t₀ w (grand u₀) sz₁

theorem certified
    (L:Placement b a.tab pc prog) (pos:δ.pc.val=pc)
    (ready:ReadyClock sc u₀ x)
    (legal:u₀.Legal) (cuts:x.book.cs.length≤2*grand u₀)
    (hdr:OnHeader δ X D₁ sz₁) (d:Pane.Directory b limit D₁ sz₁ X x.line A.name)
    (g₀:Given δ H D₁ sz₁ x.line A.name) (co:Const H.env)
    (atlas:Atlas δ D₁ sz₁ (grand u₀)) (ar:Archive δ head₁ D₁ sz₁ (grand u₀))
    (cap:Small b (D₁+103*sz₁))
    (old:Large.receipt sc u₀ x δ mapping (num₁) (vv) (mm))
    (book:Quoted sc u₀ x A H₀ mapping m t₀ w K sh₁ sz₁ V M L₀ R₀)
    (state:Virtual.StateOf H V M m t₀ w K L₀ R₀ (num₁))
    (hit:atReg H.env .hit m)
    (base:Arena.Low δ n)
    (mass:Small b (Repair.Reseat.reserve a u₀ (seedHeap x) (n+rate₁+8)))
    (bound:∀i∈(task x).xs,i<sz₁)
    (inc:limit≤n)
    (model:WordField.Model x.line A.name top S) (fit:top≤sz₁)
    (size:goal₁+9+125≤n)
    (high:D₁+103*sz₁≤X.ix (head₁+1))
    (start:Start prog u₀ (pack B X p) limit)
    (buf:Buffer a.tab S sz₁ (FiveBound.width u₀.n) D₁ X)
    (orig:Arena.Shown C B a.tab sz₁ D₁ X δ n):
    ∃υ Y j,Run C I prog ⟨δ,H⟩ (.step ⟨υ,Y⟩) j ∧ j≤rate₁ ∧
      Dock a C u₀ prog S B X sc x mapping num₁ t₀ w K (vv) (mm) A.name top
        (startAt D₁ sz₁) (Repair.Reseat.SeedStage.spanLen x) D₁ goal₁ (goal₁+9) (n+j) υ Y ∧
      Large.receipt sc u₀ x υ mapping (num₁) (vv) (mm) ∧
      Virtual.StateOf Y V M m t₀ w K L₀ R₀ (num₁) ∧ atReg Y.env .hit m ∧
      (∀i,Small b i→D₁+103*sz₁≤i→index υ i=index δ i) ∧
      OnHeader υ X D₁ sz₁ ∧
      (∀i,41≤i→i≤50→index υ i=index δ i) ∧
      (∀i,D₁+63*sz₁≤i→i<D₁+63*sz₁+2→index υ i=index δ i) ∧
      ∃U,Deck.Still H U ∧ Scratch.Washed U Y:=by
  have low:head₁+5≤D₁:=by unfold directory;omega
  have dlo:3*sz₁≤D₁:=by unfold directory physical;omega
  obtain ⟨τ,υ,Y,α,β,j,run,cost,end₁,built,stamp',reg,amount,prev,last,on,small,past,saved⟩:=
    through (C:=C) (I:=I) L pos ready legal cuts low dlo hdr d g₀ co atlas ar cap old book state hit base
      (Nat.le_trans start.prog inc) (mass.down (by unfold Repair.Reseat.reserve;omega))
  have raw:=book.equipped true true
  have engine:Engine sc u₀ Y mapping K num₁ t₀ w (vv) (mm):=
    ⟨reg.table,raw.order,raw.covers,raw.size,raw.room⟩
  have dock:=berth (a:=a) built d ready bound cuts legal (Nat.le_trans inc (Nat.le_add_right n j)) model fit
    end₁ (by omega) (mass.down (by unfold Repair.Reseat.reserve;omega)) (cap.down (by omega))
    high start buf orig small prev last hdr on engine
  have pos₀:0<sz₁:=by have:=atlas.small;have:=atlas.okay;omega
  have wide:40<head₁:=by unfold header RollRowRoute.fence RollRowRoute.bank;omega
  have a₀:=regain prev last wide (by omega) high pos₀ orig on hdr (cap.down (by omega)) small
  have bound₀:50<D₁+11*sz₁:=by omega
  refine ⟨υ,Y,j,run,cost,dock,stamp',reg,amount,past,a₀.2,?_,?_,saved⟩
  all_goals
    intro i l r
    have sm:=cap.down (show i≤D₁+103*sz₁ by omega)
    exact (last.keep _ sm (by unfold Deck.away;omega) (by unfold WordAudit.Clock.Bind.low;omega)
      (by omega)).trans (prev.frame _ sm (by unfold protectedAt;omega))
#print axioms certified
end WordAudit.Clock.Bind
