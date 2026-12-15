import WordClockGapArray
import WordClockGapPass
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open ParityPriceRead (Enc)
open WordRAM
open WordGram (Terms combination)
variable {m k j i r w b v:Nat} {mem:Mem b} {ρ:Env b}

namespace Clock.Agenda
open WordAudit.Clock.Merge
open WordRAM.Native WordRAM.Ordinary
open WordRAM.Native.Alarm
variable {M : Nat→Int} {K : Nat} {lane sideBit : Bool}
variable {saved:Mem b}
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:ParityPrice.Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}

variable {ns:List Nat} {p:Nat}

open WordClockMin (task)

open WordRAM.FieldCPU
open WordAudit.Foreign.Weave (emit width)

open WordRAM.FieldCPU.Repair.Reseat
open Cycle (loc)
open Pane (address)
variable {υ:State b f} {D₀ N shift line backup src:Nat} {X:RollCode.Tape F}


namespace Gap
open Cuts (bank gap mask dir)
variable {up:Bool} {rx tx:List Nat}

open WordClockMin (role first pair cutoff bid)
variable {r₂ r₃:Nat}

open WordAudit.Foreign.Weave
variable {s t:Slots}

variable {resultBit:Bool}

variable {postPtr:Nat→Nat}

variable {J₁ J₂:Nat→Nat}

theorem scan
    (L:Lines b pc (code pc lane up) prog) (atPc:σ.pc.val=pc)
    (bids:ReadyClock sc u x)
    (a:Position σ x sc u name D₀ N p base line lane sideBit V M mapping m J₁ J₂)
    (eq:Equipped x lane (!sideBit) H (aliasOf p name) mapping m r w (grand u) K V M sc)
    (uniq:∀i∈(task x).xs,∀j∈(task x).xs,name i=name j→i=j)
    (lo:Arena.Low σ n) (lit:Address.static (erase prog)≤n)
    (cap:Small b (D₀+101*N))
    (sm:Small b (n+fee r w (2*(task x).xs.length))):
    ∃Y τ q,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) q ∧
      q≤fee r w (2*(task x).xs.length) ∧ τ.pc.val=pc+27 ∧
      (∀i∈current x true sideBit,index τ (cache D₀ N name i+offset lane up)=
          loc line (gap x i lane (!sideBit) up)) ∧
      (∀j,Small b j→cold (current x true sideBit) (cache D₀ N name) lane up j→
        index τ j=index σ j) ∧ Scratch.Clean H Y ∧ Arena.Low τ (n+q) ∧
      τ.data=σ.data ∧ τ.out=σ.out:=by
  have lm:=(members bids true sideBit)
  have lr:=(members bids lane (!sideBit))
  have count:(current x true sideBit).length+(current x lane (!sideBit)).reverse.length≤
      2*(task x).xs.length:=by rw [List.length_reverse];omega
  have fin:Small b (n+16*((current x true sideBit).length+(current x lane (!sideBit)).reverse.length)):=
    sm.down (by
      have:=Nat.mul_le_mul count (show 16≤292+2427*r+209*w by omega)
      unfold fee;omega)
  have top:=a.mem.low
  have space:Small b 31:=cap.down (by omega)
  have hl:=Scratch.within L (by cases lane<;>cases up<;>rfl)
  have inj:∀i∈current x true sideBit,∀j∈current x true sideBit,
      cache D₀ N name i=cache D₀ N name j→i=j:=by
    intro i mi j mj eq
    exact uniq _ (lm.1 mi) _ (lm.1 mj) (by unfold cache at eq;omega)
  obtain ⟨Y,t,q,ev,sz,fixed,frame,low⟩:=
    sweepRun (C:=C) (I:=I) (σ:=σ) (placed hl) bids eq (a.board bids up)
      (schedule x lane sideBit up) inj (fun i=>lo (idx b i)) fin space
  rw [reset atPc] at ev
  obtain ⟨run,clean⟩:=Scratch.replay ev
  refine ⟨Y,_,q,run,sz.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ count) _),
    pc_val (placed L).cap,?_,?_,clean,Arena.bound lo lit run,rfl,rfl⟩
  · intro i mi
    have off:offset lane up≤4:=by cases lane<;>cases up<;>decide
    have key:=a.ids i (lm.1 mi)
    exact (index_at (cap.down (by unfold cache;omega)) (fin.down (low _))).trans (fixed i mi)
  intro j sm cold'
  exact (index_at sm (fin.down (low _))).trans (frame _ cold')

#print axioms scan
end Gap
end Clock.Agenda
end WordAudit
