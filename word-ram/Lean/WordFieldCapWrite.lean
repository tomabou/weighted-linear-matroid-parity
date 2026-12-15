import WordFieldCapLane
import WordFieldTrieStroke
namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 2800000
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
variable {d p q l : Nat} {e a₀ a₁ : Expr} {xs ys : List Nat} {f : Nat→Nat} {pick : Nat→Bool}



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

structure Panels (B:Nat) (σ:Ordinary.State b f₀) (N:Nat) (x:Sheet F P) (A D₀:Nat→Nat) : Prop where
  count:index σ 5=B+(queue x).length
  first:∀i<(queue x).length,index σ (B+i)=firstValue x A i
  last:∀i<(queue x).length,index σ (B+2*N+i)=lastValue x D₀ i
  keys:∀i<(queue x).length,index σ (B+N+i)=keyValue x i

def banner (pc:Nat) : List Code :=
  stroke keyLine 21 pc ++ stroke pLine 7 (pc+26) ++ stroke aLine 6 (pc+52)

def ticket (N:Nat) (x:Sheet F P) := 3*(Flat.Trie.charge 600 N (queue x).length+2)

theorem write (loc:Lines b pc (banner pc) prog) (atPc:σ.pc.val=pc)
    (c:Cabin root base N σ file) (src:Tally file.main N x A D₀) :
    ∃τ U q,Run C I prog ⟨σ,file⟩ (.step ⟨τ,U⟩) q ∧ q≤ticket N x ∧ τ.pc.val=pc+78 ∧
      Screen base (3*N) σ τ file U ∧ Cabin root base N τ U ∧ Panels base τ N x A D₀ := by
  obtain ⟨keys,first,last⟩:=columns src
  have size:=keys.size
  have lo:=c.tree.low
  have sec:=c.secure
  have middle:Lines b pc (stroke keyLine 21 pc) prog:=leftPart (leftPart loc)
  have right:Lines b (pc+26) (stroke pLine 7 (pc+26)) prog:=rightPart (leftPart loc)
  have left:Lines b (pc+52) (stroke aLine 6 (pc+52)) prog:=rightPart loc
  obtain ⟨s₁,Y,i,e,le,p,h,d,_,slots⟩:=Flat.Trie.paint (C:=C) (I:=I) middle atPc c keys c.middle (by omega) (by omega)
  have z:Column Y.main pLine N (queue x).length (lastValue x D₀) 600:=by rw [h.main];exact last
  obtain ⟨s₂,Z,j,f,l,q,g,w,_,nums⟩:=Flat.Trie.paint (C:=C) (I:=I) right p d z d.right (by omega) (by omega)
  have y:Column Z.main aLine N (queue x).length (firstValue x A) 600:=by rw [g.main,h.main];exact first
  obtain ⟨s₃,V,t,r,m,endAt,bk,st,cnt,prices⟩:=Flat.Trie.paint (C:=C) (I:=I) left q w y w.left (by omega) (by omega)
  have fr:Screen base (3*N) σ s₃ file V:=by
    refine ⟨?_,bk.data.trans (g.data.trans h.data),bk.out.trans (g.out.trans h.out),
      fun a x y z v=>(bk.signed _ x y z v).trans ((g.signed _ x y z v).trans (h.signed _ x y z v)),
      bk.main.trans (g.main.trans h.main),bk.aux.trans (g.aux.trans h.aux)⟩
    intro k sk a b c t
    rw [bk.keep _ sk a b c (by omega),g.keep _ sk a b c (by omega),h.keep _ sk a b c (by omega)]
  refine ⟨_,_,_,(e.append f).append r,by unfold ticket;omega,endAt,fr,st,cnt,prices,?_,?_⟩
  · intro k mk
    rw [bk.keep _ (c.limit.down (by omega)) (by omega) (by omega) (by omega) (by omega),nums _ mk]
  intro k mk
  have fit:Small b (base+N+k):=c.limit.down (by omega)
  rw [bk.keep _ fit (by omega) (by omega) (by omega) (by omega),
    g.keep _ fit (by omega) (by omega) (by omega) (by omega),slots _ mk]

#print axioms write
end Meter
end Roster.Journal
end Salary
end WordRAM.Native.Low32
