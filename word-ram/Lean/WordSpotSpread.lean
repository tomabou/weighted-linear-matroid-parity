import WordSpotJudge
import WordClockWire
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


def tunedPcAll (pc:Nat):=exitPcAll pc+width tune
def settledPcAll (pc:Nat):=LabelMap.nextPc (tunedPcAll pc)
def imageAll (pc:Nat):List Code:=laneCodeAll pc ++ (emit tune (exitPcAll pc) ++ LabelMap.code (tunedPcAll pc))

theorem sizeLaneAll (pc:Nat) : (laneCodeAll pc).length=
    width Gather.stock+1+12+15+width Squeeze.machine:=by
  simp only [laneCodeAll,List.length_append,WordAudit.Foreign.Weave.span]
  rw [show (gate (exitPcAll pc)).length=1 from rfl,
    show (reader (squeezePcAll pc) (controlPcAll pc)).length=12 from rfl,
    show (Merge.code (controlPcAll pc) (agendaPcAll pc)).length=15 from rfl]
  omega

theorem splitImageAll (placement:At pc (imageAll pc) prog) (hi:Small b (settledPcAll pc)):
    At pc (laneCodeAll pc) prog ∧ Lines b (exitPcAll pc) (emit tune (exitPcAll pc)) prog ∧
    Scatter.Layout b (tunedPcAll pc) (LabelMap.loadPc (tunedPcAll pc))
      (LabelMap.finishPc (tunedPcAll pc)) prog ∧ Small b (exitPcAll pc):=by
  have r:=placement.split (sizeLaneAll pc)
  have eq:pc+(width Gather.stock+1+12+15+width Squeeze.machine)=exitPcAll pc:=by
    unfold exitPcAll squeezePcAll controlPcAll agendaPcAll gatePcAll;omega
  rw [eq] at r
  have t:=r.2.split (WordAudit.Foreign.Weave.span tune (exitPcAll pc))
  have h:=LabelMap.layout t.2 hi
  have s:Small b (tunedPcAll pc):=hi.down (by
    unfold settledPcAll LabelMap.nextPc LabelMap.finishPc LabelMap.loadPc;omega)
  exact ⟨r.1,t.1.lines (WordAudit.Foreign.Weave.span ..) s,
    ⟨h.src,h.first,h.loop,h.endAt⟩,s.down (Nat.le_add_right _ _)⟩

theorem spreadMembers (x:Sheet F P): population x⊆(task x).xs ∧
    (population x).length≤(task x).xs.length:=by
  unfold population
  exact ⟨fun _ h=>(List.mem_filter.mp (List.mem_mergeSort.mp h)).1,
    by rw [List.length_mergeSort];exact List.length_filter_le _ _⟩

def feeAll (x:Sheet F P) (r w d N k:Nat):=priceAll x r w d+tuneFee k+Scatter.fee N k

theorem wireAll (bids:ReadyClock sc u x)
    (L:At pc (imageAll pc) prog) (sm:Small b (settledPcAll pc))
    (card:Card σ D₀ N shift x name) (seg:Split D₀ N shift p q d line backup)
    (left:p≤q) (handle:Handle σ D₀ N shift line backup)
    (r6:index σ 6=D₀+80*N) (r7:index σ 7=D₀+80*N+(united x).length)
    (stream:Loaded σ (D₀+80*N) (aliasOf shift name) (united x))
    (sz:3*(task x).xs.length≤N) (len:(task x).xs.length≤2^d)
    (plan:Pattern σ base d p q)
    (eq:Broadcast x H (aliasOf shift name) mapping m r w (grand u) K V M sc)
    (pos:σ.pc.val=pc) (low:Arena.Low σ n) (lit:Address.static (erase prog)≤n)
    (cap:Small b (n+feeAll x r w d N (population x).length)):
    ∃τ Y cost J,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) cost ∧ τ.pc.val=settledPcAll pc ∧
      Cycle.Array τ line (population x) x.line.desk.s.g.block J (pointer D₀ N name) ∧
      WordClockJump.Good (population x) x.line.desk.s.g.block J ∧
      Kept σ τ D₀ N p line (population x).length ∧ Handle τ D₀ N shift line backup ∧
      Scratch.Washed H Y ∧ Arena.Low τ (n+cost) ∧ cost≤feeAll x r w d N (population x).length:=by
  obtain ⟨lane',next',spread,sm'⟩:=splitImageAll L sm
  have posN:0<N:=by have:=seg.lp;have:=seg.rp;have:=Nat.two_pow_pos d;omega
  have start:=plan.r8
  have side:=either d p q
  have roster:RosterAll σ x d (aliasOf shift name):=by
    have lim:(united x).length≤(task x).xs.length:=List.length_filter_le _ _
    have sub:united x⊆(task x).xs:=fun _ m=>(List.mem_filter.mp m).1
    refine ⟨by rw [r6];exact stream,?_,by rw [r6,r7],by omega,?_,?_⟩
    · have:=seg.rp;have:=seg.rq;have:=Nat.two_pow_pos d;omega
    · intro i mi j mj e;exact card.inject i (sub mi) j (sub mj) (Nat.add_left_cancel e)
    intro i mi;unfold aliasOf;have:=card.pos;omega
  let xs:=population x
  obtain ⟨s,Y,a,exec,here,out,count,_,saved,clear,safety,priceAll₁⟩:=
    sortLaneAll (C:=C) (I:=I) bids lane' sm' roster plan eq pos low lit (cap.down (by unfold feeAll;omega))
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
  obtain ⟨z,j,ev,priceAll₂,finish,access,data,res⟩:=
    WordAudit.Foreign.Weave.realize (C:=C) (I:=I) (H:=Y) adj next' peak here (a:=n+a)
      (fun i=>safety (idx _ i)) (cap.down (by unfold feeAll;change n+a+tuneFee (population x).length≤_;omega))
  obtain ⟨members',num⟩:=spreadMembers x
  have hdr:=receiverShift (xs:=xs) card seg saved handle backup' out members'
    (by unfold xs;omega) (by unfold xs;omega) prepared access count plan.r13
  have first:=exec.append ev
  obtain ⟨τ,h,J,burst,tax,endAt,keep,arr,good,_⟩:=
    Scatter.run (C:=C) (I:=I) (H:=Y) hdr spread finish (Arena.bound low lit first)
      (Nat.le_trans lit (Nat.le_add_right _ _)) (cap.down (by unfold feeAll;dsimp only [xs] at *;omega))
  have stationary (i:Nat) (choice:i=17∨i=18∨i=24∨i=25∨i=26):index τ i=index σ i:=by
    have lp:=seg.lp;have lq:=seg.lq;have high:=card.low
    have line₀:=seg.out;have back₀:=seg.free
    have si:=card.cap.down (show i≤D₀+60*N by omega)
    rw [keep.regs _ si (by unfold Scatter.keep;omega) (.inl (by omega)) (.inl (by omega)),
      access _ si,prepared.keep _ (by unfold tuning;omega)]
    exact saved.same _ si (by unfold quiet;omega) (by unfold clearBand;omega)
  have home:Handle τ D₀ N shift line backup:=
    ⟨(stationary _ (by decide)).trans handle.r17,(stationary _ (by decide)).trans handle.r18,
      (stationary _ (by decide)).trans handle.r24,(stationary _ (by decide)).trans handle.r25,
      (stationary _ (by decide)).trans handle.r26⟩
  exact ⟨τ,Y,_,J,first.append burst,endAt,arr,good,hold seg left saved prepared access data res keep,home,
    clear,Arena.bound low lit (first.append burst),by unfold feeAll;unfold xs at *;omega⟩

#print axioms wireAll
end Clock.Agenda
end WordAudit
