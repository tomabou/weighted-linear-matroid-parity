import WordClockRoster
import WordClockWashed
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

def price (x:Sheet F P) (r w d:Nat):=registerFee x d+trimmedFee r w d
def quiet (i:Nat):=i<6 ∨ 11<i ∧ i≠16

structure LaneFrame (σ τ:State b f) (d p q:Nat):Prop where
  same:∀i,Small b i→quiet i→clearBand p q d i→index τ i=index σ i
  data:τ.data=σ.data
  out:τ.out=σ.out

theorem sortLane (bids:ReadyClock sc u x)
    (L:WordRAM.FieldCPU.Repair.Reseat.At pc (laneCode pc) prog) (sm:Small b (exitPc pc))
    (a:Roster σ x lane sideBit d name) (plan:Pattern σ base d p q)
    (eq:Equipped x lane sideBit H name mapping m r w (grand u) K V M sc)
    (pos:σ.pc.val=pc) (low:Arena.Low σ n) (lit:Address.static (erase prog)≤n)
    (cap:Small b (n+price x r w d)):
    ∃τ Y cost,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) cost ∧ τ.pc.val=exitPc pc ∧
      Loaded τ q name (FiveScanFast.axis (task x) lane sideBit) ∧
      index τ 8=q+(FiveScanFast.axis (task x) lane sideBit).length ∧
      Equipped x lane sideBit Y name mapping m r w (grand u) K V M sc ∧
      LaneFrame σ τ d p q ∧ Scratch.Washed H Y ∧ Arena.Low τ (n+cost) ∧ cost≤price x r w d:=by
  have at':=place L sm
  obtain ⟨y,c,run,pay,frame,endAt⟩:=build (C:=C) (I:=I) (H:=H) at' plan a pos low
    (cap.down (by unfold price;omega))
  have next:Arena.Low y (n+c):=Arena.bound low lit run
  rcases endAt with ⟨empty,pc',head⟩|⟨ys,i,k,full,len,ready,source,r13,r14⟩
  · have e:FiveScanFast.axis (task x) lane sideBit=[]:=by rw [stableAxis bids,empty];simp
    refine ⟨y,H,c,run,pc',?_,by rw [e,List.length_nil,Nat.add_zero];exact head,eq,
      ⟨?_,frame.data,frame.out⟩,Scratch.Washed.of_clean (Scratch.Clean.same H),next,by unfold price;omega⟩
    · rw [e];intro j i h;simp at h
    intro j s r h
    exact frame.same j s (by unfold quiet at r;omega) h
  have pos':=a.pos;have inj:=a.one
  rw [full] at pos' inj
  have lit':Address.static (erase prog)≤n+c:=Nat.le_trans lit (Nat.le_add_right _ _)
  obtain ⟨τ,Y,t,exec,z,done,ptr,mem,chg,clean,bill⟩:=
    orderedWashed (C:=C) (I:=I) at'.sort bids at'.squash full.symm ready plan.region eq source len
      inj pos' r13 r14 (Nat.lt_trans (by decide) plan.baseHigh) next lit'
      (cap.down (by unfold price;omega))
  refine ⟨τ,Y,_,run.append exec,z,done,ptr,mem,⟨?_,chg.data.trans frame.data,chg.out.trans frame.out⟩,
    clean,Arena.bound low lit (run.append exec),by unfold price;omega⟩
  intro j sj h band
  exact (chg.keep _ sj (by unfold quiet at h;omega) band.1 band.2).trans
    (frame.same _ sj (by unfold quiet at h;omega) band)

#print axioms sortLane
end Clock.Agenda
end WordAudit
