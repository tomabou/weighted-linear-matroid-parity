import WordClockCarrier
import WordClockAtlas
import WordClockSelector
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


def current (x:Sheet F P) (lane sideBit:Bool):=FiveScanFast.axis (task x) lane sideBit

theorem members (bids:ReadyClock sc u x) (lane sideBit:Bool):
    current x lane sideBit⊆(task x).xs ∧
    (current x lane sideBit).length≤(task x).xs.length:=by
  unfold current
  rw [stableAxis bids]
  exact ⟨fun _ h=>(List.mem_filter.mp (List.mem_mergeSort.mp h)).1,
    by rw [List.length_mergeSort];exact List.length_filter_le _ _⟩

def fee (x:Sheet F P) (r w d N k:Nat):=price x r w d+tuneFee k+Scatter.fee N k

theorem wire (bids:ReadyClock sc u x)
    (L:At pc (image pc) prog) (sm:Small b (settledPc pc))
    (card:Card σ D₀ N shift x name) (seg:Split D₀ N shift p q d line backup)
    (left:p≤q) (handle:Handle σ D₀ N shift line backup)
    (r6:index σ 6=D₀+15*N) (r7:index σ 7=D₀+15*N+(task x).xs.length)
    (r15:index σ 15=codeFlag lane sideBit)
    (sz:3*(task x).xs.length≤N) (len:(task x).xs.length≤2^d)
    (plan:Pattern σ base d p q)
    (eq:Equipped x lane sideBit H (aliasOf shift name) mapping m r w (grand u) K V M sc)
    (pos:σ.pc.val=pc) (low:Arena.Low σ n) (lit:Address.static (erase prog)≤n)
    (cap:Small b (n+fee x r w d N (current x lane sideBit).length)):
    ∃τ Y cost J,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) cost ∧ τ.pc.val=settledPc pc ∧
      Cycle.Array τ line (current x lane sideBit) x.line.desk.s.g.block J (pointer D₀ N name) ∧
      WordClockJump.Good (current x lane sideBit) x.line.desk.s.g.block J ∧
      Kept σ τ D₀ N p line (current x lane sideBit).length ∧
      Scratch.Washed H Y ∧ Arena.Low τ (n+cost) ∧ cost≤fee x r w d N (current x lane sideBit).length:=by
  obtain ⟨lane',next',spread,sm'⟩:=splitImage L sm
  have posN:0<N:=by have:=seg.lp;have:=seg.rp;have:=Nat.two_pow_pos d;omega
  have start:=plan.r8
  have side:=either d p q
  have roster:=card.inputs r6 r7 r15 (d:=d)
    (by have:=seg.lp;have:=seg.lq;omega) (by have:=seg.rp;have:=seg.rq;omega) len
  let xs:=current x lane sideBit
  obtain ⟨s,Y,a,exec,here,out,count,_,saved,clear,safety,price₁⟩:=
    sortLane (C:=C) (I:=I) bids lane' sm' roster plan eq pos low lit (cap.down (by unfold fee;omega))
  have backup':Small b (backup+N):=card.cap.down (by have:=seg.free;omega)
  have r13:index s 13=q:=(saved.same _ (card.cap.down (by have:=card.low;omega))
    (by unfold quiet;decide) (by
      have:=seg.lp;have:=seg.lq;have:=card.low
      unfold clearBand;omega)).trans plan.r13
  obtain ⟨v,adj,prepared⟩:=tuningClock xs.length (index s) (by rw [r13];exact count.symm)
  have peak:Small b (WordAudit.Foreign.Weave.peak tune):=card.cap.down (by
    have:=card.low
    have bound:WordAudit.Foreign.Weave.peak tune≤26:=by decide
    omega)
  obtain ⟨z,j,ev,price₂,finish,access,data,res⟩:=
    WordAudit.Foreign.Weave.realize (C:=C) (I:=I) (H:=Y) adj next' peak here (a:=n+a)
      (fun i=>safety (idx _ i)) (cap.down (by unfold fee;change n+a+tuneFee (current x lane sideBit).length≤_;omega))
  obtain ⟨members',num⟩:=members bids lane sideBit
  have hdr:=receiverShift (xs:=xs) card seg saved handle backup' out members'
    (by unfold xs;omega) (by unfold xs;omega) prepared access count plan.r13
  have first:=exec.append ev
  obtain ⟨τ,h,J,burst,tax,endAt,keep,arr,good,_⟩:=
    Scatter.run (C:=C) (I:=I) (H:=Y) hdr spread finish (Arena.bound low lit first)
      (Nat.le_trans lit (Nat.le_add_right _ _)) (cap.down (by unfold fee;dsimp only [xs] at *;omega))
  exact ⟨τ,Y,_,J,first.append burst,endAt,arr,good,hold seg left saved prepared access data res keep,
    clear,Arena.bound low lit (first.append burst),by unfold fee;unfold xs at *;omega⟩

#print axioms wire
end Clock.Agenda
end WordAudit
