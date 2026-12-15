import WordClockTune
import WordClockShelf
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
structure Segment (D N shift p q d line backup:Nat) : Prop where
  low:shift+N≤D+11*N
  lp:D+42*N≤p
  lq:D+42*N≤q
  rp:p+2^d≤D+48*N
  rq:q+2^d≤D+48*N
  out:D+48*N≤line
  endAt:line+N≤D+57*N
  free:D+59*N≤backup

structure Handle (σ:State b f) (D N shift line backup:Nat) :Prop where
  r17:index σ 17=D+57*N
  r18:index σ 18=line
  r24:index σ 24=shift
  r25:index σ 25=backup
  r26:index σ 26=shift+N

def pointer (D N:Nat) (name:Nat→Nat) (i:Nat):=D+57*N+2*name i
def aliasOf (shift:Nat) (name:Nat→Nat) (i:Nat):=shift+name i
def headerOf (D N:Nat) (name:Nat→Nat) (i:Nat):=address D N (name i)

theorem receiver (a:Card σ D₀ N shift x name) (seg:Segment D₀ N shift p q d line backup)
    (frame:LaneFrame σ τ d p q) (setup:Handle σ D₀ N shift line backup)
    (cap:Small b (backup+N))
    (out:Merge.Loaded τ q (aliasOf shift name) xs) (inBank:xs⊆(task x).xs)
    (len:3*xs.length≤N) (bound:xs.length≤2^d)
    (tune:Prepared (index τ) xs.length (index υ))
    (r8:index τ 8=q+xs.length) (r13:index σ 13=q):
    LabelMap.Setup υ shift N backup (D₀+57*N) q line xs
      (pointer D₀ N name) (aliasOf shift name) (headerOf D₀ N name) x.line.desk.s.g.block:=by
  obtain ⟨low,lp,lq,rp,rq,o,en,space⟩:=seg
  have above:=a.low;have nonzero:=a.pos
  have pos:0<N:=by
    have t:=Nat.two_pow_pos d
    omega
  have eq (j:Nat) (l:12≤j) (h:j≤26) (ne:j≠16): index τ j=index σ j:=
    frame.same _ (cap.down (by omega)) (by unfold quiet;omega) (by unfold clearBand;omega)
  have fixed (j:Nat) (l:24≤j) (h:j≤26):index υ j=index σ j:=
    (tune.keep _ (by unfold tuning;omega)).trans (eq _ (by omega) h (by omega))
  have stable (j:Nat) (l:D₀+11*N≤j) (h:j<D₀+59*N) (off:j<D₀+42*N∨D₀+48*N≤j):
      index υ j=index σ j:=
    (tune.keep _ (by unfold tuning;omega)).trans
      (frame.same _ (cap.down (by omega)) (by unfold quiet;omega) (by unfold clearBand;omega))
  have r18: index τ 18=line:=(eq _ (by decide) (by decide) (by decide)).trans setup.r18
  have r17: index τ 17=D₀+57*N:=(eq _ (by decide) (by decide) (by decide)).trans setup.r17
  have eq13:index τ 13=q:=(eq _ (by decide) (by decide) (by decide)).trans r13
  refine ⟨a.pos,by omega,by unfold loc;omega,cap,?_,?_,?_,?_,tune.r13.trans r17,
    tune.r20.trans r8,tune.r21.trans eq13,by rw [tune.r22,r18],by rw [tune.r23,r18],
    (fixed _ (by decide) (by decide)).trans setup.r24,
    (fixed _ (by decide) (by decide)).trans setup.r25,
    (fixed _ (by decide) (by decide)).trans setup.r26⟩
  · intro j i e
    have lt:j<xs.length:=(List.getElem?_eq_some_iff.mp e).choose
    exact ⟨by unfold LabelMap.wall loc;omega,
      (tune.keep _ (by unfold tuning;omega)).trans (out _ _ e)⟩
  · exact fun i m=>⟨name i,a.bound _ (inBank m),rfl,rfl⟩
  · intro i m
    have hit:=inBank m
    have l:=a.bound i hit
    unfold pointer
    refine ⟨?_,(stable _ (by omega) (by omega) (by omega)).trans (a.slot _ hit).2.2.1⟩
    unfold LabelMap.wall loc
    omega
  intro i m
  have hit:=inBank m
  have l:=a.bound i hit
  unfold headerOf address
  refine ⟨by unfold LabelMap.wall loc;omega,
    (stable _ (by omega) (by omega) (.inl (by omega))).trans (a.slot _ hit).2.2.2.2⟩

#print axioms receiver
end Clock.Agenda
end WordAudit
