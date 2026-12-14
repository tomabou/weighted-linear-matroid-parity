import PortChartGaugeCells

/-! Read the head cell through real index indirections. In particular the mask bit is fetched from the very array that later masks the rank vector. -/
namespace PortGauge
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun)
open PortPivot (Bid)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live Returned)

open StencilGaugeLane (flags)
open StencilClipLane (Bits)
open StencilPivotBuild (probe firstFee)
open PortChart.PriceBank (At ptrs read)
open StencilPivotWindow (ceiling bounds)
open StencilShearScalar (Preserve Saved)
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
namespace Seek
variable {F P : Type} {u : Input F P} {t : Table} {d r : Nat} {x y z : Ctrl F P}
    {i j k n p : Nat} {ys : List Nat} {H : Nat→Bool} {rev : Bool} {s s₂ : Store F}
    {l : Nat} {a : Recipe .rect (2*l) (4*l+1)}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P} {q : Query P} {f : Nat→ParityPrice.Lex P}

def fetchList : List Atom := [.get 35 30,.inc 30,.get 31 30,.inc 30,.get 32 30,
  .inc 30,.get 33 30,.inc 30,.get 31 31]
def fetch := block fetchList

structure Fetched (q : Query P) (x : Ctrl F P) (i : Nat) : Prop where
  raw : x.index 35=i
  bit : x.index 31=q.bit i
  score : PriceBank.read x (ptrs 32 33)=q.score i

theorem fetchRun (sc : Scalars P) (h : Ready u q x (i::ys)) (hi : i<physical u.n) :
    ∃ y, Runs sc u fetch x y 9 ∧ Window x y ∧ y.index 30=x.index 30+4 ∧ Fetched q y i := by
  let y := after sc x fetchList
  have m := h.cells.1
  have lo := h.low
  have start := h.bank.addr
  have bit : x.index (x.index 27+i)=q.bit i := h.bank.bits.data _ hi
  have g : x.index (x.index 30+1)=x.index 27+i := m.gate
  have f : x.index (x.index 30)=i := m.raw
  refine ⟨y,straight sc u x _,⟨?_,fun _ _ _=>rfl,rfl,rfl⟩,?_,?_,?_,?_⟩
  · intro j hj;unfold Fixed at hj
    simp only [y,fetchList,after,act];repeat rw [set_ne _ _ (by omega)]
  · simp [y,fetchList,after,act,setI,put]
  · simp [y,fetchList,after,act,setI,put,f]
  · simp [y,fetchList,after,act,setI,put,g,bit,
      show x.index 30+1≠30 by omega,show x.index 30+1≠35 by omega,
      show x.index 27+i≠30 by omega,show x.index 27+i≠31 by omega,
      show x.index 27+i≠32 by omega,show x.index 27+i≠33 by omega,
      show x.index 27+i≠35 by omega]
  rw [←m.pair]
  simp [word,PriceBank.read,ptrs,Adr.atReg,y,fetchList,after,act,setI,put,
    show x.index 30+2≠30 by omega,show x.index 30+2≠31 by omega,
    show x.index 30+2≠35 by omega,show x.index 30+3≠30 by omega,
    show x.index 30+3≠31 by omega,show x.index 30+3≠32 by omega,
    show x.index 30+3≠35 by omega]

#print axioms fetchRun
end Seek
end PortGauge

