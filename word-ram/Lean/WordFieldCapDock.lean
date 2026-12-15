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
set_option maxHeartbeats 550000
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
def costBound (u:Input F P) (r w:Nat) := 6*grand u*WordAudit.Clock.tax u r w+14

theorem transfer (C:Codec F f₀) (file:File b) (weights:Ix b→Word b)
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
    (model:WordField.Model x.pre.line names top S)
    (topFit:top≤J.N) (span':Span b (seedHeap x.pre) base len)
    (low:arena recipe.tab J+J.N*9≤base) (high':base+2*len≤rootAt (header recipe.tab) J.N)
    (buf:Buffer recipe.tab S J.N (width J.u.n) (arena recipe.tab J) X)
    (latch:X.ix 27=base) (head:X.ix 8=firstNode (seedHeap x.pre) base 0)
    (size:z+125≤n)
    (room:Small b (reserve recipe J.u (seedHeap x.pre) (n+costBound J.u r w₀+8)))
    (stock:Localized sc J.u x.pre dec m V M names base len n
      (lower b C (pack orig X front.length)) (seedHeap x.pre)
      (header recipe.tab) (rootAt (header recipe.tab) J.N))
    (wired:WordAudit.Clock.Heap.Seed.Wired sc J.u x.pre dec m V M (WordClockMin.pair sc x.pre) (lower b C (pack orig X front.length))
      (seedHeap x.pre) base 0 0) :
    ∃τ U q,Run C ⟨Ordinary.image b C J.u,weights⟩ (program recipe.tab front back)
        (state C file (pack orig X front.length)) (.step ⟨τ,U⟩) q ∧ q≤costBound J.u r w₀ ∧
      receipt sc J.u x.pre τ dec m V M ∧
      Dock recipe C J.u (program recipe.tab front back) S orig X sc x.pre dec m r w₀ K V M names top
        base len (arena recipe.tab J) (start recipe.tab front+33) z (n+q) τ U ∧
      Virtual.StateOf U V₀ M₀ rows r w₀ K lhs rhs m ∧ atReg U.env .hit rows ∧
      Held recipe.tab J.N X τ orig C ∧ Supply U.main J.N x A D₀ ∧ Backed file U ∧
      (∃σ₀ σ₁:Ordinary.State b f₀,Exact file U σ₀ σ₁ J.N (startAt (header recipe.tab) J.N)) := by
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
  have first:header recipe.tab≤arena recipe.tab J:=by
    change header recipe.tab≤header recipe.tab+8+3*J.N;omega
  have ceiling:=FieldCPU.Trie.room en.big hdr
  have ht:base+2*len≤X.ix (header recipe.tab+1):=by
    unfold FieldCPU.Trie.startAt at ceiling
    omega
  refine ⟨τ,U,q,e,fee,res,⟨model,topFit,span',low,ht,first,vis,
    ready pre wide q,buf,tw.trans latch,by omega,?_,stock.carry span' (by omega) high' frame (Nat.le_add_right n q),⟨pos,ei.trans head⟩,eng,wired.keep ?_⟩,
    both.1,both.2,kept,src,bk,eq⟩
  · apply room.down;unfold FieldCPU.Repair.Reseat.reserve;omega
  intro i lo hi
  have:=span'.size
  exact frame i (by omega) (by omega) (span'.cap.down (by omega))
#print axioms transfer
end Large
end Meter
end Roster.Journal
end Salary
end WordRAM.Native.Low32
