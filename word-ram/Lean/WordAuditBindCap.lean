import WordAuditBindInk
import WordClockAtlas
import WordFieldCapFolder
import WordFieldCapKeep
import WordFieldRange
import WordClockCapFund
import WordFieldRosterSides
namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {P F : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} 
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}


namespace Salary
open PortController (span totalColumns)
open WordOrbit
open WordSize (now)
open WordOrbit.Address (axes)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
open ParityGuard (Role move)
variable {x y z : Sheet F P} {a : Ready sc u x} {D E G : PortLedger.Record} {bill : Bill}
    {T : TensorBlocks.Table}

variable {send : Nat→Nat} {w : Books P} {L : List Nat}
    {o : Nat} {h' : Mem b}
open WordOrbit.Raw (changed)






namespace Roster.Journal
open Ingest (Config Incoming Same bit)
open PortEpoch.Physical.Sparse (reals hitCuts)
open WordOrbit.Packed (flip)
open Source (contactAt)
open ParityConnectGate (turn swapGate popLength)
open ParityBud (ends pop)
open ParityPeelPass (Gate)
open ParityBare (stay)
variable {H : Harvest F P} {B : List Nat} {routes : Nat→List Nat}

open ParityLayout (dr dc)
open WordOrbit.Packed (Dense renew)

variable {c : Cursor sc u}

open Codegen (Billable)
open Flat (atAxis)
variable {d p q l : Nat} {e a₀ a₁ : Expr} {xs ys : List Nat} {f : Nat→Nat} 



open Carry.Switch.Residual (Dues)
variable {N : Nat}



variable {g z' : Mem b} {e₀ e₁ : Expr} {k' : Nat}

open WordOrbit.Stamp (Patch Birth rest charge)
variable {W : Books P} {loss : Option Nat} {gate : Option (Birth F P)}

open WordBootGate (save ownEnv)
open WordBootWeightAbs (compAt)
open WordBootAuxCPU (atPC)
variable {f₀ : Nat} {C : Codec F f₀} {I : InputROM b f₀} {σ : Ordinary.State b f₀}
    {file : File b} {prog : List Code} {pc : Nat}
open PortBill (physical)
open WordRelative.Source (Reach)
open Chrono Chrono.Tint ParityUnits
variable {tick : WordAudit.Tick F P} {rel : Bool}
namespace Meter
open WordClockMin (falling)
open Ingest (dir)
open Alarm (capLegs)
open WordAudit.Clock.Cap (queue)
variable {e₂ : Expr}
open Flat.Trie
open Probe (index Lines)
open WordAudit.Clock.Cap (Mirrored View)
variable {A D₀:Nat→Nat} {base root:Nat} {τ:Ordinary.State b f₀}

open Alarm (Ground Label)
open WordClockMin (role hgt)
variable {V:Store} {M:Nat→Int} {dec:Coord→Option Nat}


namespace Large
open FieldCPU.Trie (Open project rootAt startAt Board)
open FieldCPU (link Start state)
open FieldCPU.Gauss (high arena)
open StencilPort (header)
open RollCode (pack)
variable {J:PortChart.Job F P} {X:RollCode.Tape F} {orig:ParityCode.Ctrl F P}
    {front back:List Code} {weights:Ix b→Word b}


open WordAudit.Clock.Cap (Engine)
variable {w₀ K alt:Nat} {U:File b}

open Alarm (ReadyClock)

open FiveIndexCost (depth)



open Probe (set set_ok set_index setpc)





open FieldCPU.Trie (indexAt)




open FieldCPU.Repair.Reseat (Dock Between Localized Span reserve seedHeap)
open WordAudit.Clock.Heap.Seed (Wired firstNode)
open WordClockMin (pair)
open StencilRelink (Buffer)
open FiveBound (width)

variable {recipe:RollKernel.Recipe .rect (2*k) (4*k+1)} {S:FiveStore.Store F}
   {top len z:Nat} {names:Nat→Nat} {lhs rhs:Nat→Nat} {rows:Nat} {V₀:Store} {M₀:Nat→Int}

open WordAudit.Foreign.Weave (OnHeader Surface)
open WordAudit.Clock.Agenda.Shelf (Atlas)
open Probe (Lines)
local notation "yard₀" => arena (RollKernel.Recipe.tab recipe) J
theorem openCap (C:Codec F f₀) (file:File b) (weights:Ix b→Word b)
    (front back:List Code)
    (pre:Start (program recipe.tab front back) J.u (pack orig X front.length) n)
    (hdr:J.header=header recipe.tab) (dim:X.ix (header recipe.tab)=J.N)
    (endAt:high J≤X.ix (header recipe.tab+1)) (budget:Small b (n+(1428*J.N+348)))
    (wide:Small b (start recipe.tab front+33))
    (s:Supply file.main J.N x A D₀)
    {a:Ready sc J.u x} (en:Enabled recipe.tab sc J.u x) (step:Debit a D y E bill)
    (ticks:bill.ticks=1) (track:Tracked J.u x D)
    (act:Accounts sc J.u x V M dec m A D₀) (fit:m≤64*J.N)
    (engine:Engine sc J.u file dec K m r w₀ V M)
    (price:Virtual.StateOf file V₀ M₀ rows r w₀ K lhs rhs m)
    (hit:atReg file.env .hit rows)

    (surf:Surface file.main J.N x names)
    (dir:Pane.Directory b n (yard₀) J.N X x.line names)
    (lim:∀i∈axes x,names i<J.N)
    (intro:Lines b (start recipe.tab front+33) WordAudit.Clock.Bind.flags (program recipe.tab front back))
    (view:Atlas (lower b C (pack orig X front.length)) (yard₀) J.N (grand J.u)):
    ∃δ Z q,Run C ⟨Ordinary.image b C J.u,weights⟩ (program recipe.tab front back)
        (state C file (pack orig X front.length)) (.step ⟨δ,Z⟩) q ∧ q≤costBound J.u r w₀+2 ∧
      δ.pc.val=start recipe.tab front+33+2 ∧ receipt sc J.u x.pre δ dec m V M ∧
      Held recipe.tab J.N X δ orig C ∧
      FieldCPU.Arena.Shown C orig recipe.tab J.N (yard₀) X δ (n+q) ∧
      OnHeader δ X (yard₀) J.N ∧ Atlas δ (yard₀) J.N (grand J.u) ∧
      Deck.Given δ Z (yard₀) J.N x.pre.line names ∧ Const Z.env ∧
      Virtual.StateOf Z V₀ M₀ rows r w₀ K lhs rhs m ∧ atReg Z.env .hit rows ∧
      ReadyClock sc J.u x.pre ∧ Pane.Directory b n (yard₀) J.N X x.pre.line names ∧
      Supply Z.main J.N x A D₀:=by
  obtain ⟨τ,U,q,e,l,pos,res,kept,vis,_,ei,tw,eng,src,bk,eq⟩:=
    proceed (J:=J) (T:=recipe.tab) (X:=X) (orig:=orig) C file weights front back pre hdr dim
      endAt budget wide s en step ticks track act fit engine
  have fee:q≤costBound J.u r w₀:=l
  have both:=bk.keep price hit (budget.down (by omega))
  have frame:Between (lower b C (pack orig X front.length)) τ
      (header recipe.tab) (rootAt (header recipe.tab) J.N):=by
    intro i lo hi sm
    rw [kept.keep _ sm (.inr (.inr (.inl ⟨lo,hi⟩))),FieldCPU.Trie.indexAt sm
      (budget.down (Nat.le_trans (pre.moves.2 i) (by omega)))]

  have num:0<J.N:=by have:=view.small;have:=view.okay;omega
  have spacing:header recipe.tab≤(yard₀):=by
    change header recipe.tab≤header recipe.tab+8+3*J.N;omega
  have bound:rootAt (header recipe.tab) J.N=(yard₀)+96*J.N:=by
    change header recipe.tab+8+99*J.N=header recipe.tab+8+3*J.N+96*J.N;omega
  have space:Small b ((yard₀)+60*J.N):=budget.down (by have:=dir.hi;omega)
  have on:OnHeader τ X (yard₀) J.N:=by
    intro i a z
    exact kept.keep i (space.down (by omega)) (by omega)
  have plan:Atlas τ (yard₀) J.N (grand J.u):=by
    apply view.keep
    intro i lo hi
    have s₁:=WordAudit.Clock.Agenda.Shelf.small _ view.okay
    have s₂:=view.small
    unfold WordAudit.Clock.Agenda.Shelf.links at hi
    unfold WordAudit.Clock.Agenda.Shelf.cells at lo hi
    exact frame _ (by omega) (by omega) (space.down (by omega))
  have small:Small b 66:=budget.down (by omega)
  obtain ⟨σ₀,σ₁,original⟩:=eq
  obtain ⟨_,_,trail,clock⟩:=WordAudit.Clock.Bind.cleared en step ticks
  have d:=WordAudit.Clock.Bind.sweptDir dir trail
  have paint:=WordAudit.Clock.Bind.colors surf s original trail small
  have now:=WordAudit.Clock.Bind.givenAt d space on (fun i v=>lim i (by rw [trail.structural.2.2.2.1] at v;exact v)) paint
  obtain ⟨r₃,co,place⟩:=WordAudit.Clock.Bind.resetFlags (H:=U) (C:=C) (I:=⟨Ordinary.image b C J.u,weights⟩) intro pos small
  refine ⟨go τ _,WordAudit.Clock.Bind.litFile U,_,e.append r₃,Nat.add_le_add_right fee _,place,?_,?_,?_,on,?_,?_,co,
    WordAudit.Clock.Bind.litState both.1,both.2,clock,d,src⟩
  · exact res.keep (small.down (by decide)) (fun _ _ _ _=>rfl)
  · exact ⟨kept.keep,kept.data,kept.out⟩
  · exact ⟨vis.keep,vis.data,vis.out,fun i l=>Nat.le_trans (vis.low i l) (by omega)⟩
  · exact plan.keep (fun _ _ _=>rfl)
  exact ⟨now.low,now.extent,now.bound,now.ready,now.absent⟩
#print axioms openCap
end Large
end Meter
end Roster.Journal
end Salary
end WordRAM.Native.Low32
