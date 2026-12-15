import WordAuditPairCursor
namespace WordAudit.Pairs.Reply
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open PortEpoch.Physical.Sparse (bitReal doorBits)
open WordAudit.Foreign.Weave (response)
open WordAudit.Foreign.Notify (entry)
open WordOrbit.Address (axes)
open WordRAM WordRAM.Native WordRAM.Native.Low32
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {bill : Bill} {D E : Record}
  {b k d i j l N:Nat} {name:Nat→Nat} {M h:Mem b} {t:WordAudit.Tick F P} {δ:ParityPrice.Lex P}
local notation "Q" => (qtile u x k)

open WordWide (lit)
open WordRAM.Native.Low32.Ingest (bit)
open WordRAM.Native.Low32.Chrono.Tint (Reads load)
open WordAudit.Nest (Tabs Axis Output shield)
variable {ρ:Env b} {a' y' z':Mem b} {xs:List Nat} {g top p l₀ n q:Nat} {e e₁:Expr} {v:Int}

open BoardWalk
variable {s:Frontline F P} {pred pred':Nat→Prop} {q₀:Tiles}

variable {e₂:Expr} {G:ParityBR.Graph Nat} {L:List Nat}

open WordRAM.Ordinary
open WordRAM.Native.Low32.Flat
open Freeze (passage gap advance setReg)
open Probe (Lines)
variable {f pc:Nat} {C:Codec F f} {I:InputROM b f} {σ:State b f}
  {prog:List Code} {S U:File b} {A:Mem b}

open WordAudit.Pairs.Build (Aim Half)
open WordBootAuxCPU (atPC inst leAt jumpAt)
open WordBootGate (captureAt save captured)
open WordBootCursor (bump addAt bump_other bump_read write_other write_read write)
open Probe (index)
open StencilPivotQueue (Pairs)
variable {Y V:File b} {τ υ:State b f} {ps:StencilPivotQueue.Pairs}

open RollCode (Tape pack setI)
open WordRAM.FieldCPU (Start state)
open StencilPort (header)
open StencilRelink (Buffer)
open PortChart.Exit.Doorway.Resident (Panel Peeled)
variable {X Z:Tape F} {ctrl:Ctrl F P} {tab:TensorBlocks.Table} {W ptr ret:Nat}
    {T:FiveStore.Store F} {rows cols:List Nat}

def consumed (X:Tape F):Tape F:=setI X 28 (X.ix 29)
def before (b:Nat) (C:Codec F f) (ctrl:Ctrl F P) (X:Tape F) (pc:Nat):State b f:=
  lower b C (pack ctrl X pc)

theorem lower_ix (C:Codec F f) (ctrl:Ctrl F P) (pc:Nat) (lim:Small b i) (size:Small b (X.ix i)):
    index (before b C ctrl X pc) i=X.ix i:=by
  simp only [index,before,lower,pack,idx_eq lim,idx_eq size]

theorem words (C:Codec F f) (ctrl:Ctrl F P) (pc:Nat) (sm:∀i,Small b (X.ix i))
    (fit:Small b (p+2*ps.length)) (v:StencilPivotQueue.words X p ps):
    stream (before b C ctrl X pc) p ps:=by
  induction ps generalizing p with
  | nil=>trivial
  | cons e tail ih=>
    obtain ⟨d,r⟩:=e
    rw [stream]
    rw [StencilPivotQueue.words] at v
    rw [List.length_cons] at fit
    exact ⟨(lower_ix C ctrl pc (fit.down (by omega)) (sm p)).trans v.1,
      (lower_ix C ctrl pc (fit.down (by omega)) (sm (p+1))).trans v.2.1,ih (fit.down (by omega)) v.2.2⟩

theorem queue (C:Codec F f) (ctrl:Ctrl F P) (pc:Nat) (sm:∀i,Small b (X.ix i))
    (v:Peeled tab T N W ptr p name q₀ rows Z X) (lo:28<p):
    ∃ps:StencilPivotQueue.Pairs,ps.Perm (rows.map (fun i=>(name i,name (q₀.mate i)))) ∧
    Queue (before b C ctrl X pc) ps:=by
  obtain ⟨ps,l,w⟩:=v.pairs
  have n:ps.length=rows.length:=l.length_eq.trans (List.length_map _)
  have bnd:=v.stop
  have bound:Small b (X.ix 29):=sm 29
  have sx:Small b (X.ix 28):=sm 28
  have st:=v.start
  have c₁:Small b 28:=sx.down (by omega)
  have c₂:Small b 29:=sx.down (by omega)
  refine ⟨ps,l,?_⟩
  constructor <;> rw [lower_ix C ctrl pc c₁ sx,st]
  · omega
  · rw [lower_ix C ctrl pc c₂ bound,bnd];omega
  exact words C ctrl pc sm (bound.down (by omega)) w

theorem repack (a:Safe (before b C ctrl X pc) τ) (stop:index τ 28=index (before b C ctrl X pc) 29)
    (fit:Small b 29) (ret:Nat): go τ ret=before b C ctrl (consumed X) ret:=by
  have same:τ.ix=(before b C ctrl (consumed X) ret).ix:=by
    funext i
    apply Fin.ext
    have e:idx b i.val=i:=Fin.ext (idx_eq i.isLt)
    have f:index τ i.val=((before b C ctrl (consumed X) ret).ix i).val:=by
      by_cases eq:i.val=28
      · rw [eq,stop]
        simp only [index,before,lower,pack,consumed,setI,ParityMachine.put,eq,ite_true,idx_eq fit]
      rw [a.1 i.val i.isLt eq]
      simp only [index,before,lower,pack,consumed,setI,ParityMachine.put,ite_eq_right eq,e]
    exact (show (τ.ix i).val=index τ i.val from by rw [index,e]).trans f
  unfold go
  rw [same,a.2.1,a.2.2]
  rfl

theorem safe (i:Nat) (ne:i≠28) : (consumed X).ix i=X.ix i:=by
  simp [consumed,setI,ParityMachine.put,ne]

theorem protectedBuf (v:Buffer tab T N W ptr X) (lo:28<X.ix (header tab+1)):
    Buffer tab T N W ptr (consumed X):=by
  have low:49≤header tab:=by unfold header RollRowRoute.fence RollRowRoute.bank RollRoute.base;omega
  refine FieldCPU.Arena.preserve v (fun i pin=>safe i ?_) rfl
  unfold FieldCPU.Arena.pinned at pin
  omega

theorem remaining (v:Start prog u (pack ctrl X ret) n) (base:pc+7≤n):
    Start prog u (pack ctrl (consumed X) (pc+7)) n:=by
  refine ⟨⟨base,?_⟩,v.prog,v.rows,v.pairs,v.columns⟩
  intro i
  change (consumed X).ix i≤n
  by_cases l:i=28
  · rw [l]
    exact v.moves.2 29
  rw [safe _ l]
  exact v.moves.2 i

#print axioms queue
#print axioms repack
end WordAudit.Pairs.Reply
