import WordClockRestartStamp
import WordClockRestartPlant
import WordFieldDimension
namespace WordRAM.Native.Pane.Restart
open Ordinary Probe Lean.Grind ParityCode ForestLine.Executable
open PortChart.Exit PortChart.Exit.RoundState.Rotor
open PortBill (physical)
open PortController (grand)
open WordRelative.Source
open WordOrbit.Address (axes initial)
open Low32 Low32.Chrono Low32.Chrono.Tint
open Consult.Track Consult.Track.Flow
open WordBootAuxCPU (atPC)
set_option maxHeartbeats 1100000
set_option maxRecDepth 5600
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {x:Sheet F P} {sc:Scalars P} {u:Input F P} {c:Cursor sc u}
  {D N n b f i j k l pc:Nat} {T:TensorBlocks.Table} {H G J:File b} {h:Mem b}
  {σ τ υ:State b f} {C:Codec F f} {I:InputROM b f} {prog:List Code}
  {X Y:RollCode.Tape F}

open WordAudit.Foreign.Weave
variable {s t z:Slots} {g w d r:Nat}

namespace Plant
open WordAudit.Clock.Agenda
open WordAudit.Foreign
open StencilPort (header)
open FieldCPU FieldCPU.Arena
open RollCode (pack Tape)
open StencilRelink (Buffer)
variable {B:Ctrl F P} {S:FiveStore.Store F}

open ParityPriceDigits (count)
local notation "NN" => physical u.n
local notation "GG" => grand u

def combined (d:Nat):=copy 19 1 ⋈ₛ Selector.load 12 (d+5) 64 ⋈ₛ
    cell 12 10 ⋈ₛ cell 12 11 ⋈ₛ whole d
def expense (N g:Nat):=68*N+8+fee N g
def freeAt (D N i:Nat):Prop:=frame D N i ∧ (i<D+63*N ∨ D+63*N+2≤i)
theorem fits (hd:36<d):peak (combined d)≤d+5:=by
  have up:=Primer.upper d (by omega)
  change max (peak (Primer.pre d)) (max (peak Primer.placement) (max (peak Primer.orientation)
    (max (peak Primer.finish) (peak Primer.sockets)))) ≤ d+5 at up
  have ad:peak (Selector.advance 12 64)=22:=by decide
  have w:peak Weave.program≤26:=by decide
  have sh:peak shelve≤36:=by decide
  have fe:peak fetch≤36:=by decide
  change max 19 (max (max (max 12 (d+5)) (peak (Selector.advance 12 64)))
    (max 12 (max 12 (max (peak shelve) (max (max (peak (Primer.pre d)) (peak Primer.placement))
      (max (peak Weave.program) (peak fetch)))))))≤d+5
  omega

theorem seed (hd:36<d) (base:s (d+5)+N=D) (num:s d=N) (low:d+5<D) (cells:s 1=N)
    (first:s 10=u.g) (last:s 11=count u) (even:u.m%2=0) (pos:0<GG) (smallg:32*GG≤N)
    (room:Small b (D+48*N)):
    ∃t,Paint (combined d) s t (expense N GG) ∧
      Holds t (Shelf.cells D N) (Agenda.agenda (Shelf.height GG) (Shelf.lbuf D N GG)
        (Shelf.rbuf D N GG) (Shelf.span GG)) ∧
      t (D+63*N)=u.g ∧ t (D+63*N+1)=count u ∧ ∀i,freeAt D N i→t i=s i:=by
  obtain ⟨t1,p1,e1,r1⟩:=Primer.moved s 19 1
  rw [cells] at e1
  obtain ⟨t2,p2,e2,r2⟩:=Selector.plus t1 12 (d+5) 64 (by decide) (by decide)
  rw [e1] at p2 e2
  rw [r1 (d+5) (by omega)] at e2
  have e₂:t2 12=D+63*N:=by omega
  obtain ⟨t3,p3,e3,z,r3⟩:=publish t2 12 10 e₂
    ((r2 10 (by decide) (by decide)).trans ((r1 10 (by decide)).trans first)) (by omega)
  obtain ⟨t4,p4,e4,_,r4⟩:=publish t3 12 11 z
    ((r3 11 (by decide) (by omega)).trans ((r2 _ (by decide) (by decide)).trans ((r1 _ (by decide)).trans last))) (by omega)
  have keep (i:Nat) (ok:freeAt D N i):t4 i=s i:=by
    unfold freeAt frame retain at ok
    rw [r4 _ (by omega) (by omega),r3 _ (by omega) (by omega),r2 _ (by omega) (by omega),r1 _ (by omega)]
  have start:t4 (D+63*N)=u.g:=(r4 _ (by omega) (by omega)).trans e3
  have dim:u.g+u.m/2+2*(u.m/2)=GG:=by unfold grand ParityPriceDigits.count;omega
  obtain ⟨t,z₁,atlas,frame₁⟩:=compile hd (m:=u.m/2)
    (show t4 (d+5)+N=D by rw [keep _ (by unfold freeAt frame;omega),base])
    ((keep _ (by unfold freeAt frame;omega)).trans num) (by omega) start e4
    (by omega) dim pos smallg room
  refine ⟨t,(p1.join (p2.join (p3.join (p4.join z₁)))).le (by unfold expense;omega),atlas,
    (frame₁ _ (by unfold frame;omega)).trans start,(frame₁ _ (by unfold frame;omega)).trans e4,
    fun i v=>(frame₁ _ v.1).trans (keep _ v)⟩

#print axioms seed
#print axioms fits
end Plant

end WordRAM.Native.Pane.Restart

