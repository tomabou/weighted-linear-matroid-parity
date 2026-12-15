import WordGrowRosterMax
import WordGrowRosterMounted
import WordGrowRosterLabels
namespace WordAudit.Foreign.Weave.Roster
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary ParityCode
open ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open RollCode (pack)
open WordRAM.FieldCPU (state Start)
open StencilRelink (Buffer)
open Probe (Lines)
open StencilPort (header)
open Low32 Low32.Chrono Low32.Chrono.Tint
open Consult.Track.Flow
open Consult.Track.Flow.Fuse.Stage (Crossed)
open FieldCPU.Repair.Reseat (At)
open PortBill (physical)
open WordOrbit.Address (axes)
set_option maxHeartbeats 950000
set_option maxRecDepth 6900
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f pc n k N D w t₀ top:Nat}
  {C:Codec F f} {I:InputROM b f} {H J:File b} {u:Input F P} {T:TensorBlocks.Table}
  {Y X Z:RollCode.Tape F} {G:Ctrl F P} {S:FiveStore.Store F} {prog:List Code}
  {xs:List Nat} {l:Labels} {name:Nat→Nat} {x:Sheet F P} {a:RollKernel.Recipe .rect (2*k) (4*k+1)}

theorem Complete.header (done:Complete X Y l D N xs)
    (d:Pane.Directory b n D N X x.line name) (low:26<D):
    Score.Source Y.ix D N (axes x) name x.line.desk.s.g.block:=by
  intro i hi r
  have frame (k:Nat) (lo:D+11*N≤k) (up:k<D+14*N):Y.ix k=X.ix k:=
    done.frame k (by omega) (by omega) (by omega)
  change (∀j∈axes x,name j=i→x.line.desk.s.g.block j<r) ↔
    (Y.ix (Pane.address D N i+2)<N→Y.ix (Pane.address D N i)<r)
  rw [frame _ (by unfold Pane.address;omega) (by unfold Pane.address;omega),
      frame _ (by unfold Pane.address;omega) (by unfold Pane.address;omega)]
  constructor
  · intro h slot
    by_cases live:Pane.live x.line name i
    · obtain ⟨j,m,rfl⟩:=live
      rw [(d.hdr _ m).block];exact h j m rfl
    rw [d.absent i hi live] at slot
    omega
  intro h j m e;subst i
  rw [←(d.hdr _ m).block]
  exact h (by rw [(d.hdr _ m).label];exact hi)

theorem Complete.retain (done:Complete X Y l D N xs)
    (f:∀i,Score.kept i→Z.ix i=Y.ix i) (mem:Z.mem=Y.mem) (lo:26<D):
    Complete X Z l D N xs:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,mem.trans done.mem,?_⟩
  · intro j i hit;rw [f _ (by unfold Score.kept;omega)];exact done.list _ _ hit
  all_goals first | (rw [f _ (by unfold Score.kept;decide)];first
    |exact done.r12|exact done.r13|exact done.r14|exact done.r16|exact done.r17|exact done.r18
    |exact done.r19|exact done.r20|exact done.r21|exact done.r24|exact done.r26) | skip
  intro i k a b
  exact (f _ (by unfold Score.kept;omega)).trans (done.frame _ k a b)

def rosterMaxAt (T:TensorBlocks.Table) (p:Nat):List Code:=
  rosterAt T p++emit Score.peakAt (p+258)
theorem rosterMaxLen (T:TensorBlocks.Table) (p:Nat):(rosterMaxAt T p).length=277:=by
  rw [rosterMaxAt,List.length_append,rosterLen,span,Score.size]
def maxRoom (n N:Nat):=room n N+Score.charge N
def maxFee (N:Nat):=500100*(N+1)

theorem score
    (C:Codec F f) (I:InputROM b f) (H:File b)
    (site:At pc (emit Score.peakAt pc) prog)
    (start:Start prog u (pack G Y pc) n)
    (old:Buffer T S N w D Y)
    (hd:header T+5≤D) (hi:D+49*N≤Y.ix (header T+1))
    (cap:Small b (n+Score.charge N)) (endAt:pc+19≤n)
    (d:Pane.Directory b t₀ D N X x.line name) (done:Complete X Y l D N xs)
    (lim:∀i∈axes x,name i<N):
    ∃Z j,Run C I prog (state C H (pack G Y pc))
        (.step (state C H (pack G Z (pc+19)))) j ∧ j≤Score.charge N ∧
        Start prog u (pack G Z (pc+19)) (n+Score.charge N) ∧
        Buffer T S N w D Z ∧ Complete X Z l D N xs ∧
        Z.ix 25=Desk.spare ((axes x).map x.line.desk.s.g.block):=by
  have low:=StencilQuiet.low T
  have lo:26<D:=by omega
  obtain ⟨t,body,v,keep⟩:=Score.full (done.header d lo) (by omega) done.r16 old.live.factors.dim lim
  have loc:=site.lines (n:=19) (by rw [span,Score.size]) (cap.down (by omega))
  have high:Y.ix (header T+1)≤n:=start.moves.2 (header T+1)
  obtain ⟨j,run,fee,st⟩:=drawTape C I H body loc start
    (cap.down (by rw [Score.ports];omega)) cap (by rw [Score.size];omega)
  rw [Score.size] at run st
  refine ⟨_,_,run,fee,st,?_,done.retain (Z:=shift Y t) keep rfl lo,v⟩
  exact FieldCPU.Arena.preserve old
    (fun i h=>keep _ (by unfold FieldCPU.Arena.pinned at h;unfold Score.kept;omega)) rfl

#print axioms score
end WordAudit.Foreign.Weave.Roster
