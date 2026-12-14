import PortChartGaugeExecute

/-! Physical two-column cache for first-contact tests. A scalar move either initializes plus/minus prices, adds one nonnegative cut payment to both, or advances over a vanished incidence. No sign or price oracle is evaluated. -/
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

def scalar (init on : Bool) : Cmd :=
  let inc := block [.inc 12,.inc 13,.inc 14]
  let plus := block [.addW (.ptr 13) (.ptr 13) (.ptr 12),
                     .addW (.ptr 14) (.ptr 14) (.ptr 12)]
  let start := block [.subW (.ptr 13) (.ptr 12) (.ptr 12),
                      .subW (.ptr 14) (.ptr 13) (.ptr 12),
                      .addW (.ptr 13) (.ptr 13) (.ptr 12)]
  (if init then start else if on then plus else skip) ;;ₚ inc

def applyTo {T : Type} [Add T] [Neg T] (init on positive : Bool) (a b : T) :=
  if init then (if positive then a else -a)
  else if on then b+a else b

variable [IntModule P]

structure Scalar (x y : Ctrl F P) (init on : Bool) : Prop where
  ix : ∀ i,i<12 ∨ 14<i → y.index i=x.index i
  source : y.index 12=x.index 12+1
  upper : y.index 13=x.index 13+1
  lower : y.index 14=x.index 14+1
  field : y.field=x.field
  result : y.result=x.result
  outside : ∀i,i≠x.index 13 → i≠x.index 14 → y.value i=x.value i
  plus : y.value (x.index 13)=applyTo init on true (x.value (x.index 12)) (x.value (x.index 13))
  minus : y.value (x.index 14)=applyTo init on false (x.value (x.index 12)) (x.value (x.index 14))

variable [Field F] [DecidableEq F] [LE P] [DecidableLE P]

theorem scalarRun (sc : Scalars P) (u : Input F P) (init on : Bool)
    (low : x.index 12<x.index 13) (apart : x.index 13<x.index 14) :
    ∃ y, Runs sc u (scalar init on) x y 6 ∧ Scalar x y init on := by
  let tail : List Atom := [.inc 12,.inc 13,.inc 14]
  cases init with
  | true =>
    let ops : List Atom := [.subW (.ptr 13) (.ptr 12) (.ptr 12),
        .subW (.ptr 14) (.ptr 13) (.ptr 12),.addW (.ptr 13) (.ptr 13) (.ptr 12)]
    let v := after sc x ops
    let y := after sc v tail
    refine ⟨y,(straight sc u x ops).seq (straight sc u v tail),
      ?_,rfl,rfl,rfl,rfl,rfl,?_,?_,?_⟩
    · intro i hi;simp only [y,v,tail,ops,after,act,setV];repeat rw [set_ne _ _ (by omega)]
    · intro i h g;simp [y,v,tail,ops,after,act,setI,setV,put,Adr.atReg,h,g]
    · simp [y,v,tail,ops,after,act,setI,setV,put,Adr.atReg,applyTo,
        show x.index 13≠x.index 14 by omega,show x.index 12≠x.index 13 by omega,
        show x.index 12≠x.index 14 by omega];grind only
    simp [y,v,tail,ops,after,act,setI,setV,put,Adr.atReg,applyTo,
      show x.index 14≠x.index 13 by omega,show x.index 12≠x.index 13 by omega];grind only
  | false =>
    cases on with
    | true =>
      let ops : List Atom := [.addW (.ptr 13) (.ptr 13) (.ptr 12),.addW (.ptr 14) (.ptr 14) (.ptr 12)]
      let v := after sc x ops
      let y := after sc v tail
      refine ⟨y,((straight sc u x ops).seq (straight sc u v tail)).mono (by decide),
        ?_,rfl,rfl,rfl,rfl,rfl,?_,?_,?_⟩
      · intro i hi;simp only [y,v,tail,ops,after,act,setV];repeat rw [set_ne _ _ (by omega)]
      · intro i h g;simp [y,v,tail,ops,after,act,setI,setV,put,Adr.atReg,h,g]
      · simp [y,v,tail,ops,after,act,setI,setV,put,Adr.atReg,applyTo,
          show x.index 13≠x.index 14 by omega]
      simp [y,v,tail,ops,after,act,setI,setV,put,Adr.atReg,applyTo,
        show x.index 14≠x.index 13 by omega,show x.index 12≠x.index 13 by omega]
    | false =>
      refine ⟨_,((Runs.skip sc u x).seq (straight sc u x tail)).mono (by decide),
        ?_,rfl,rfl,rfl,rfl,rfl,fun _ _ _=>rfl,rfl,rfl⟩
      intro i hi;simp only [tail,after,act];repeat rw [set_ne _ _ (by omega)]

#print axioms scalarRun
end Cache
end PortGauge

