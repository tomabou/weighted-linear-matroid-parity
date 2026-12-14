import PortChartGaugeStored

/-! Each payment pass reads its mask pointer from the same seven-word record used by the gauge controller. The input price remains fixed for the whole pass. -/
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
namespace Cache
variable {F P : Type} {u : Input F P} {t : Table} {d r : Nat} {x y z : Ctrl F P}
    {i j k n p : Nat} {ys : List Nat} {H : Nat→Bool} {rev : Bool} {s s₂ : Store F}
    {l : Nat} {a : Recipe .rect (2*l) (4*l+1)}

open PortChart.Replay (Untouched hop jumped hopRun)
open Seek (Query Ready Bank Cells)
variable {K A B J M N R E W : Nat} {q : Query P}

open Deck (value)
open ParityPrice (Lex)
variable {S D L : Nat} {init on : Bool}
open PortChart.Exit (Books)
open ParityShieldPort (depth)
variable {w : Books P} {ks : List Nat} {m g h₀ : Nat→Lex P}

def locate := block [.mov 17 12,.inc 17,.inc 17,.inc 17,.get 17 17]
def pay := (locate ;;ₚ vector false) ;;ₚ Replay.many 12 7
def amount (N : Nat) := 5+fee N+7

variable [IntModule P]

theorem Stored.same (a : Stored x N S g m) (e : y.value=x.value) : Stored y N S g m := by
  constructor
  · intro i hi;rw [←a.target _ hi,value,value,e]
  intro i hi;rw [←a.score _ hi,value,value,e]

variable [Field F] [DecidableEq F] [LE P] [DecidableLE P]

theorem locateRun (sc : Scalars P) (u : Input F P) (a : Entry x N S J E)
    (lo : 49≤J) :
    ∃ y,Runs sc u locate x y 5 ∧ Frame x y S N ∧ y.index 12=J ∧
      y.index 17=y.index (J+3) ∧ y.value=x.value := by
  let ops : List Atom := [.mov 17 12,.inc 17,.inc 17,.inc 17,.get 17 17]
  let y := after sc x ops
  refine ⟨y,straight sc u x _,⟨?_,rfl,rfl,fun _ _=>rfl⟩,a.start,?_,rfl⟩
  · intro i h;unfold fixed at h
    simp only [y,ops,after,act]; repeat rw [set_ne _ _ (by omega)]
  simp [y,ops,after,act,setI,put,a.start,show J+3≠17 by omega]

theorem payRun (sc : Scalars P) (u : Input F P) (a : Entry x N S J E)
    (c : Raw x N S J w k) (d : Stored x N S g m) :
    ∃ y,Runs sc u pay x y (amount N) ∧ Frame x y S N ∧ Entry y N S (J+7) E ∧
      Stored y N S g (bump w k m) := by
  obtain ⟨v,p,e,atJ,r,old⟩ := locateRun sc u a c.low
  have start := e.entry a atJ
  have reading := e.move c
  have h : Supply false (w.sets k) J S (v.index (J+3)) N v :=
    ⟨reading.addr,start.n,start.zero,
     fun i _=>by simpa [source,stride] using c.top,
     fun q=>False.elim (Bool.false_ne_true q),fun _=>reading.data⟩
  obtain ⟨z,q,b⟩ := vectorRun sc u h atJ start.cache r
  have pos : z.index 12=J := by simpa [source,stride] using b.cursor
  have data := b.bumped reading.pay (d.same old)
  let y := setI z 12 (J+7)
  have step : Runs sc u (Replay.many 12 7) z y 7 := by
    rw [show y=setI z 12 (z.index 12+7) by rw [pos]]
    exact Replay.manyRun sc u z _ _
  have fin : Frame z y S N :=
    ⟨fun _ ok=>set_ne _ _ (by unfold fixed at ok;omega),rfl,rfl,fun _ _=>rfl⟩
  have f := (e.trans b.frame).trans fin
  exact ⟨y,(p.seq q).seq step,f,f.entry a (set_eq _ _ _),data.same rfl⟩

#print axioms payRun
end Cache
end PortGauge

