import WordClockRestartFilm
import WordClockPrimerPlant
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

def retain (i:Nat):Prop:=i<7 ∨ i=9
def shelve:Plot:=copy 27 0 ⋈ₛ copy 28 1 ⋈ₛ copy 29 2 ⋈ₛ copy 30 3 ⋈ₛ copy 31 4 ⋈ₛ
  copy 32 5 ⋈ₛ copy 33 6 ⋈ₛ copy 36 9
def fetch:Plot:=copy 0 27 ⋈ₛ copy 1 28 ⋈ₛ copy 2 29 ⋈ₛ copy 3 30 ⋈ₛ copy 4 31 ⋈ₛ
  copy 5 32 ⋈ₛ copy 6 33 ⋈ₛ copy 9 36

theorem backup (s:Slots):∃t,Paint shelve s t 8 ∧
    (∀i,retain i→t (27+i)=s i) ∧ (∀i,36<i→t i=s i):=by
  refine ⟨_,⟨_,Draw.join (Draw.op _ (.mov (.reg 27) (.reg 0))) (Draw.join (Draw.op _ (.mov (.reg 28) (.reg 1))) (Draw.join (Draw.op _ (.mov (.reg 29) (.reg 2))) (Draw.join (Draw.op _ (.mov (.reg 30) (.reg 3))) (Draw.join (Draw.op _ (.mov (.reg 31) (.reg 4))) (Draw.join (Draw.op _ (.mov (.reg 32) (.reg 5))) (Draw.join (Draw.op _ (.mov (.reg 33) (.reg 6))) (Draw.op _ (.mov (.reg 36) (.reg 9))))))))),by decide⟩,?_,?_⟩
  · intro i g
    have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=9:=by unfold retain at g;omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>rfl
  intro i l
  simp only [Weave.action,Weave.target,port]
  repeat rw [write_not (by omega)]

theorem restore (s:Slots):∃t,Paint fetch s t 8 ∧
    (∀i,retain i→t i=s (27+i)) ∧ (∀i,9<i→t i=s i):=by
  refine ⟨_,⟨_,Draw.join (Draw.op _ (.mov (.reg 0) (.reg 27))) (Draw.join (Draw.op _ (.mov (.reg 1) (.reg 28))) (Draw.join (Draw.op _ (.mov (.reg 2) (.reg 29))) (Draw.join (Draw.op _ (.mov (.reg 3) (.reg 30))) (Draw.join (Draw.op _ (.mov (.reg 4) (.reg 31))) (Draw.join (Draw.op _ (.mov (.reg 5) (.reg 32))) (Draw.join (Draw.op _ (.mov (.reg 6) (.reg 33))) (Draw.op _ (.mov (.reg 9) (.reg 36))))))))),by decide⟩,?_,?_⟩
  · intro i g
    have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=9:=by unfold retain at g;omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>rfl
  intro i l
  simp only [Weave.action,Weave.target,port]
  repeat rw [write_not (by omega)]

def whole (d:Nat):=shelve ⋈ₛ Primer.fresh d ⋈ₛ Weave.program ⋈ₛ fetch
def fee (N g:Nat):=632*N+496+700000*(g*g)
def frame (D N i:Nat):Prop:=retain i ∨ (36<i ∧ (i<D+42*N ∨ D+48*N≤i))

theorem compile {z m:Nat}
    (hd:36<d) (base:s (d+5)+N=D) (num:s d=N) (lo:d<D)
    (first:s (D+63*N)=z) (last:s (D+63*N+1)=z+m)
    (small:m≤N) (eqg:z+m+2*m=g) (pos:0<g) (smallg:32*g≤N)
    (room:Small b (D+48*N)):
    ∃t,Paint (whole d) s t (fee N g) ∧
      Holds t (Shelf.cells D N) (Agenda.agenda (Shelf.height g) (Shelf.lbuf D N g)
        (Shelf.rbuf D N g) (Shelf.span g)) ∧
      ∀i,frame D N i→t i=s i:=by
  obtain ⟨x₀,saved,carry,away⟩:=backup s
  obtain ⟨v,a,k,l,r,q⟩:=Primer.before (h:=d) (by omega)
    (show x₀ (d+5)+N=D by rw [away _ (by omega),base])
    ((away _ hd).trans num) (by omega) ((away _ (by omega)).trans first)
    ((away _ (by omega)).trans last) small eqg pos smallg
  obtain ⟨w,c,j,_,f⟩:=Primer.place v k l r pos smallg
  have z₀:=Shelf.space pos smallg room
  obtain ⟨u₀,e,t,g₀⟩:=Weave.first j z₀.low z₀.left z₀.right z₀.room z₀.storage z₀.exactN
  obtain ⟨z₁,h,j₁,j₂⟩:=restore u₀
  have bounds:=Shelf.layout (D₀:=D) pos smallg
  unfold Shelf.rbuf Shelf.lbuf at bounds
  have sz:=Shelf.small g pos
  have cost₀:=Weave.charge_bound (N:=Shelf.span g) (D:=Shelf.height g) pos (by omega) (by omega)
  have ab (i:Nat) (hi:26<i) (off:i<Shelf.cells D N ∨ Shelf.mark D N g≤i):u₀ i=x₀ i:=
    (g₀ _ hi off).trans ((f _ (.inl (.inr (.inr hi)))).trans (q.keep _ (.inr (.inr hi))))
  refine ⟨z₁,(saved.join ((a.join c).join (e.join h))).le (by unfold fee;omega),?_,?_⟩
  · intro i y m₀
    exact (j₂ _ (by unfold Shelf.cells;omega)).trans (t.slots _ _ m₀)
  intro i y
  rcases y with p|⟨l₀,y⟩
  · have ub:i≤9:=by unfold retain at p;omega
    exact (j₁ i p).trans ((ab (27+i) (by omega) (by unfold Shelf.cells;omega)).trans (carry i p))
  exact (j₂ i (by omega)).trans ((ab _ (by omega) (by unfold Shelf.cells;omega)).trans (away _ l₀))

#print axioms compile
end Plant

end WordRAM.Native.Pane.Restart

