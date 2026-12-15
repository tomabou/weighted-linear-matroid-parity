import WordFieldCapSnap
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
set_option maxHeartbeats 700000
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


structure Held (T:TensorBlocks.Table) (N:Nat) (X:RollCode.Tape F) (τ:Ordinary.State b f₀)
    (orig:ParityCode.Ctrl F P) (C:Codec F f₀) : Prop where
  keep:∀i,Small b i→(i<7 ∨ i=9 ∨ (header T≤i ∧ i<rootAt (header T) N) ∨
    startAt (header T) N+3*N≤i)→index τ i=X.ix i
  data:τ.data=fun z=>C.enc (X.mem z.val)
  out:τ.out=orig.result.map (Ordinary.row b)

theorem ceiling (T:TensorBlocks.Table) : 49≤header T := by
  unfold header RollRowRoute.fence RollRowRoute.bank RollRoute.base
  omega

variable {W:RollCode.Tape F} {v₀ v₁ v₂:Ordinary.State b f₀} {p₀:Nat}

theorem held (lo:Small b 35) (size:∀i,Small b (X.ix i))
    (p:Board (header T) N (pocket X) W)
    (q:Exact file U (lower b C (pack orig W p₀)) v₀ N (startAt (header T) N))
    (s:Aside v₀ v₁) (y:Marked v₁ v₂) (z:Returned v₂ τ) :
    Held T N X τ orig C := by
  have base:=ceiling T
  have rr:header T<rootAt (header T) N:=by unfold rootAt;omega
  have eq:startAt (header T) N=rootAt (header T) N+128*N:=rfl
  have fr (i:Nat) (small:Small b i)
      (range:i<3∨i=9∨(32≤i∧i≤35)∨(header T≤i∧i<rootAt (header T) N)∨startAt (header T) N+3*N≤i)
      (sv:Small b ((pocket X).ix i)): index v₂ i=(pocket X).ix i := by
    have kept:=p.keep i (by omega) (by omega) (by omega) (by omega)
      (by unfold FieldCPU.Trie.spare;omega) (by omega) (by unfold FieldCPU.Trie.outside;omega)
    rw [y.keep _ small (by omega),s.keep _ small (by omega),
       q.keep _ small (by omega) (by omega) (by omega) (by omega) (by omega),
       indexAt small (by rw [kept];exact sv),kept]
  refine ⟨?_,?_,z.out.trans (y.out.trans (s.out.trans q.out))⟩
  · intro i m a
    by_cases sm:3≤i∧i≤6
    · have v:=saved (X:=X) i sm.1 sm.2
      rw [z.backed i sm.1 sm.2,fr _ (lo.down (by omega)) (by omega) (by rw [v];exact size _),v]
    have v:=unchangedPocket (X:=X) i (by omega)
    rw [z.keep i m (by omega),fr _ m (by omega) (by rw [v];exact size _),v]
  rw [z.data,y.data,s.data,q.data]
  change (fun z:Ix b=>C.enc (W.mem z.val))=_
  rw [p.same];rfl

theorem Held.shown (a:Held T J.N X τ orig C) (e:high J≤X.ix (header T+1))
    (big:4≤J.u.m) (hdr:J.header=header T)
    (l:FieldCPU.Arena.Low τ n) : FieldCPU.Arena.Shown C orig T J.N (arena T J) X τ n:=by
  have r:=FieldCPU.Trie.room big hdr
  refine ⟨?_,a.data,a.out,fun _ _=>l _⟩
  intro i m p
  apply a.keep i m
  unfold FieldCPU.Arena.pinned at p
  omega
#print axioms held
#print axioms Held.shown
end Large
end Meter
end Roster.Journal
end Salary
end WordRAM.Native.Low32
