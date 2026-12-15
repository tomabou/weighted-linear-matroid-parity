import WordFieldCapCarry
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
set_option maxHeartbeats 500000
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




variable {W:RollCode.Tape F} {v₀ v₁ v₂:Ordinary.State b f₀} {p₀:Nat}

theorem settleKeep (L:Lines b (pc+26) (finish pc) prog)
    (cap:Small b 35) (size:∀i,Small b (X.ix i))
    (out:parked sc u x pc (pc+28) v₁ dec m V M)
    (board:Board (header T) N (pocket X) W)
    (ex:Exact file U (lower b C (pack orig W p₀)) v₀ N (startAt (header T) N))
    (hold:Aside v₀ v₁) (num:index v₁ 19=N) :
    ∃τ i,Run C I prog ⟨v₁,U⟩ (.step ⟨τ,U⟩) i ∧ i≤6 ∧ τ.pc.val=pc+33 ∧
      receipt sc u x τ dec m V M ∧ Held T N X τ orig C ∧ index τ 19=N ∧
      index τ 8=X.ix 8 ∧ index τ 27=X.ix 27 ∧ (∀i,Small b i→41≤i→i<header T→index τ i=X.ix i) := by
  have L₁:Lines b (pc+26) (flag (pc+26)) prog:=leftPart L
  have L₂:Lines b (pc+29) restore prog:=rightPart L
  obtain ⟨v₂,i,r₃,a₃,p₃,e₃,y₃⟩:=mark (C:=C) (I:=I) (file:=U) L₁ (cap.down (by decide)) out
  obtain ⟨τ,r₄,p₄,z₄⟩:=putBack (C:=C) (I:=I) (file:=U) L₂ cap p₃
  have pinned:=held (orig:=orig) (p₀:=p₀) (C:=C) cap size board ex hold y₃ z₄
  have fixed (i:Nat) (sz:Small b i) (l:i=8∨i=27∨(41≤i∧i<header T)) : index τ i=X.ix i:=by
    have lo:=ceiling T
    have r:header T≤rootAt (header T) N:=by unfold rootAt;omega
    have r':header T≤startAt (header T) N:=by unfold FieldCPU.Trie.startAt;omega
    have kept:=board.keep i (by omega) (by omega) (by omega) (by omega)
      (by unfold FieldCPU.Trie.spare;omega) (by omega) (by unfold FieldCPU.Trie.outside;omega)
    have eq:=kept.trans (unchangedPocket i (by omega))
    rw [z₄.keep _ sz (by omega),y₃.keep _ sz (by omega),hold.keep _ sz (by omega),
      ex.keep _ sz (by omega) (by omega) (by omega) (by omega) (by omega),
      indexAt sz (by rw [eq];exact size _),eq]
  refine ⟨τ,_,r₃.append r₄,by omega,p₄,e₃.keep (cap.down (by decide)) (fun _ h _ _=>z₄.keep _ h (by omega)),
    pinned,?_,fixed _ (cap.down (by decide)) (.inl rfl),fixed _ (cap.down (by decide)) (.inr (.inl rfl)),
    fun i sz a b=>fixed i sz (.inr (.inr ⟨a,b⟩))⟩
  rw [z₄.keep _ (cap.down (by decide)) (by decide),y₃.keep _ (cap.down (by decide)) (by decide),num]
theorem proceedKeep (C:Codec F f₀) (file:File b) (weights:Ix b→Word b)
    (front back:List Code) (pre:Start (program T front back) J.u (pack orig X front.length) n)
    (hdr:J.header=header T) (dim:X.ix (header T)=J.N)
    (endAt:high J≤X.ix (header T+1)) (budget:Small b (n+(1428*J.N+348)))
    (wide:Small b (start T front+33))
    (s:Supply file.main J.N x A D₀)
    {a:Ready sc J.u x} (en:Enabled T sc J.u x) (step:Debit a D y E bill)
    (ticks:bill.ticks=1) (track:Tracked J.u x D)
    (act:Accounts sc J.u x V M dec m A D₀) (fit:m≤64*J.N)
    (engine:Engine sc J.u file dec K m r w₀ V M) :
    ∃τ U q,Run C ⟨Ordinary.image b C J.u,weights⟩ (program T front back)
        (state C file (pack orig X front.length)) (.step ⟨τ,U⟩) q ∧
      q≤6*grand J.u*WordAudit.Clock.tax J.u r w₀+14 ∧
      τ.pc.val=start T front+33 ∧ receipt sc J.u x.pre τ dec m V M ∧
      Held T J.N X τ orig C ∧
      FieldCPU.Arena.Shown C orig T J.N (arena T J) X τ (n+q) ∧
      index τ 19=J.N ∧ index τ 8=X.ix 8 ∧ index τ 27=X.ix 27 ∧ Engine sc J.u U dec K m r w₀ V M ∧
      Supply U.main J.N x A D₀ ∧ Backed file U ∧
      (∃σ₀ σ₁:Ordinary.State b f₀,Exact file U σ₀ σ₁ J.N (startAt (header T) J.N)) ∧
      (∀i,Small b i→41≤i→i<header T→index τ i=X.ix i) := by

  have lo:=ceiling T
  obtain ⟨j,l,z,r₁⟩:=prefixRun (T:=T) (orig:=orig) (X:=X) sc C file weights front back pre (budget.down (by omega))
  have p:(pocket X).ix (header T)=J.N:= (unchangedPocket _ (by omega)).trans dim
  have highY:high J≤(pocket X).ix (header T+1):=by rw [unchangedPocket _ (by omega)];exact endAt
  have wd:Small b (start T front+26):=wide.down (Nat.add_le_add_left (by decide) _)
  have we:Small b (start T front+28):=wide.down (Nat.add_le_add_left (by decide) _)
  have budget':Small b (n+j+(1428*J.N+343)):=budget.down (by omega)
  obtain ⟨W,v₀,v₁,U,d,r₂,a₂,o₂,p₂,q₂,s₂,h₂,t₂,bk⟩:=
    tried (T:=T) (J:=J) (orig:=orig) (X:=pocket X) (alt:=start T front+28)
      C file weights (head front) (finish (start T front)++back) z hdr p highY
      budget' wd we s en step ticks track act fit engine
  have cap:Small b 35:=budget.down (by omega)
  have size:∀i,Small b (X.ix i):=fun i=>budget.down (Nat.le_trans (pre.moves.2 i) (by omega))
  obtain ⟨τ,i,r₃,a₃,p₃,e₃,h₃,d₃,b₃,c₃,ret⟩:=settleKeep
    (pc:=start T front) (p₀:=after T (head front).length) (I:=⟨Ordinary.image b C J.u,weights⟩)
    (T:=T) (orig:=orig) (C:=C) (X:=X) (W:=W) (v₀:=v₀) (v₁:=v₁)
    (line T front back wide) cap size o₂ p₂ q₂ s₂ h₂
  have all:Run C ⟨Ordinary.image b C J.u,weights⟩ (program T front back)
      (state C file (pack orig X front.length)) (.step ⟨τ,U⟩) (j+(d+i)):=
    r₁.append (r₂.append r₃)
  have lv:FieldCPU.Arena.Low (lower b C (pack orig X front.length)) n:=
    FieldCPU.Arena.init (C:=C) (b:=b) pre
  have tv:FieldCPU.Arena.Low τ (n+(j+(d+i))):= FieldCPU.Arena.bound (C:=C)
    (s:=state C file (pack orig X front.length)) (t:=⟨τ,U⟩)
    (q:=program T front back) lv pre.prog all
  have vis:=Held.shown (J:=J) h₃ endAt en.big hdr tv
  have valid:=Exact.supply q₂ s a (budget.down (by omega)) (budget.down (by omega))
  exact ⟨τ,U,_,all,by omega,p₃,e₃,h₃,vis,d₃,b₃,c₃,t₂,valid,bk,⟨_,_,q₂⟩,ret⟩
#print axioms proceedKeep
end Large
end Meter
end Roster.Journal
end Salary
end WordRAM.Native.Low32

