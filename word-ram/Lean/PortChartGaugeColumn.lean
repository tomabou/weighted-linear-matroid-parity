import PortChartGaugeScalar

/-! Cache the two components in physical order. Neither component of a later source can alias a written cache word. -/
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

def pair (init on : Bool) := scalar init on ;;ₚ scalar init on

variable [IntModule P]
structure Pair (x y : Ctrl F P) (init on : Bool) : Prop where
  ix : ∀i,i<12 ∨ 14<i → y.index i=x.index i
  source : y.index 12=x.index 12+2
  upper : y.index 13=x.index 13+2
  lower : y.index 14=x.index 14+2
  field : y.field=x.field
  result : y.result=x.result
  outside : ∀i,i<x.index 13 ∨ x.index 13+4≤i → y.value i=x.value i
  plus : value y (x.index 13)=applyTo init on true (value x (x.index 12)) (value x (x.index 13))
  minus : value y (x.index 14)=applyTo init on false (value x (x.index 12)) (value x (x.index 14))

theorem Scalar.two (a : Scalar x y init on) (b : Scalar y z init on)
    (lo : x.index 12+2≤x.index 13) (e : x.index 14=x.index 13+2) : Pair x z init on := by
  have r := a.source
  have d := a.upper
  have l := a.lower
  refine ⟨fun _ m=>(b.ix _ m).trans (a.ix _ m),by rw [b.source,r],by rw [b.upper,d],
    by rw [b.lower,l],b.field.trans a.field,b.result.trans a.result,?_,?_,?_⟩
  · intro i hi
    exact (b.outside _ (by omega) (by omega)).trans (a.outside _ (by omega) (by omega))
  · rw [value,b.outside _ (by omega) (by omega),a.plus,←d,b.plus,d,r,
      a.outside (x.index 12+1) (by omega) (by omega),
      a.outside (x.index 13+1) (by omega) (by omega)]
    cases init <;> cases on <;> rfl
  rw [value,b.outside _ (by omega) (by omega),a.minus,←l,b.minus,l,r,
    a.outside (x.index 12+1) (by omega) (by omega),
    a.outside (x.index 14+1) (by omega) (by omega)]
  cases init <;> cases on <;> rfl

variable [Field F] [DecidableEq F] [LE P] [DecidableLE P]

theorem pairRun (sc : Scalars P) (u : Input F P) (init on : Bool)
    (lo : x.index 12+2≤x.index 13) (e : x.index 14=x.index 13+2) :
    ∃ y,Runs sc u (pair init on) x y 12 ∧ Pair x y init on := by
  obtain ⟨y,p,a⟩ := scalarRun (x:=x) sc u init on (by omega) (by omega)
  obtain ⟨z,q,b⟩ := scalarRun (x:=y) sc u init on
    (by rw [a.source,a.upper];omega) (by rw [a.upper,a.lower];omega)
  exact ⟨z,p.seq q,a.two b lo e⟩

#print axioms pairRun
end Cache
end PortGauge

