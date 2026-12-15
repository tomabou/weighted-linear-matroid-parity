import WordClockCuts
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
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

namespace Clock.Cuts
open WordAudit.Clock.Merge
open WordRAM.Native WordRAM.Ordinary
open WordRAM.Native.Alarm
variable {M : Nat→Int} {K : Nat} {lane sideBit : Bool}
variable {saved:Mem b}
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}

variable {ns:List Nat} {p:Nat}


open WordClockMin (task role pair bid first cutoff)
open WordRAM.Native.Stitch WordPairMachine
variable {test:Nat→Bool} {up:Bool} {r₁ r₂ r₃ : Nat}

def launch (sc:Scalars P) (x:Sheet F P) (k:Nat) (lane:Bool) :=
  if lane then half sc (WordClockMin.hgt x k-WordClockMin.o x)
  else WordClockMin.hgt x k-WordClockMin.o x

theorem keys (send:role x k=.plus) (hit:i∈raw x lane sideBit) :
    legs sc x (k,i)=(launch sc x k lane,quoteKey sc x lane i) := by
  have eq:= (laneInfo hit).2.2
  have h:WordClockMin.both x (k,i)=lane:=by simp [WordClockMin.both,send,eq]
  rw [legs,h,quoteKey,launch,bankKey]
  cases lane <;> rfl

theorem mounted (bids:ReadyClock sc u x) (send:role x k=.plus)
    (eq:Equipped x lane sideBit H name mapping m r w (grand u) K V M sc)
    (a:Alarm.Label sc (Ground u) V M mapping m r₁ (launch sc x k lane))
    (v:Pivot sc u x up mapping m r₂ r₃ V M) :
    Desk sc u x lane sideBit up (mask x k lane up) H name mapping K m r w r₁ r₂ r₃ V M := by
  refine actualDesk bids send eq.table eq.order eq.covers eq.size eq.room ?_ v
  intro i hit
  rw [keys send hit]
  exact ⟨a,eq.stored _ hit⟩

def gap (x:Sheet F P) (k:Nat) (lane sideBit up:Bool) :=
  ((bank x lane sideBit).filter (dir up (mask x k lane up))).length

theorem feed (L:Lines b pc (code up pc stop) prog) (atPc:σ.pc.val=pc) (fin:Small b stop)
    (bids:ReadyClock sc u x) (send:role x k=.plus)
    (eq:Equipped x lane sideBit H name mapping m r w (grand u) K V M sc)
    (a:Alarm.Label sc (Ground u) V M mapping m (index σ 3) (launch sc x k lane))
    (v:Pivot sc u x up mapping m (index σ 4) (index σ 5) V M)
    (tape:Data σ base (tree up (FiveScanFast.height (task x)) q (bank x lane sideBit).length base))
    (ptr:index σ 7=base) (zero:index σ 2=0)
    (lo:7<q) (hi:Small b (q+1+(bank x lane sideBit).length))
    (cells:Loaded σ (q+1) name (bank x lane sideBit)) :
    ∃τ Y t, Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) t ∧ τ.pc.val=stop ∧
      index τ 6=q+gap x k lane sideBit up ∧
      Equipped x lane sideBit Y name mapping m r w (grand u) K V M sc ∧
      Loaded τ (q+1) name (bank x lane sideBit) ∧
      Frame σ τ ∧ t≤5+FiveScanFast.height (task x)*(274+2427*r+209*w) := by
  obtain ⟨τ,Y,t,run,z,res,paid,frame,c⟩:=actualRun (C:=C) (I:=I) L atPc fin bids
    (mounted bids send eq a v) rfl rfl rfl tape ptr zero lo hi cells
  exact ⟨τ,Y,t,run,z,res,⟨paid.table,eq.stored,eq.order,eq.covers,eq.size,eq.room⟩,
    kept (by omega) hi cells frame,frame,c⟩

theorem unbounded (h:first x=none) (bids:ReadyClock sc u x) (send:role x k=.plus) :
    gap x k lane sideBit true=(bank x lane sideBit).length := by
  unfold gap
  refine congrArg List.length (List.filter_eq_self.mpr ?_)
  intro i hit
  rw [bank,stableAxis bids] at hit
  have up := (quoteCut bids send (List.mem_mergeSort.mp hit)).2.2
  simp [dir,mask,up,cutoff,h]

#print axioms feed
#print axioms unbounded
end Clock.Cuts
end WordAudit

