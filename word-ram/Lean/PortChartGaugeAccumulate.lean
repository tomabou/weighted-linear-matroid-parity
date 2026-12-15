import PortChartGaugeColumn

/-! One cache element. Initialization streams signed endpoint prices, while each subsequent sweep reads precisely one stored incidence bit and reuses the same cut price across the row. -/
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

def select (init : Bool) :=
  if init then pair true true else block [.get 19 17] ;;ₚ
    fork (.le 19 20) (pair false false) (pair false true)
def advance (init : Bool) : List Atom :=
  [.inc 13,.inc 13,.inc 14,.inc 14,.inc 15,.inc 17]++
    (if init then [] else [.dec 12,.dec 12])
def body (init : Bool) := select init ;;ₚ block (advance init)
def tmp (x : Ctrl F P) (init : Bool) :=
  if init then x else setI x 19 (x.index (x.index 17))
def fixed (i : Nat) := i<12 ∨ i=16 ∨ i=18 ∨ 20≤i
def stride (init : Bool) := if init then 2 else 0

variable [IntModule P]

structure Applied (x y : Ctrl F P) (init on : Bool) : Prop where
  ix : ∀i,fixed i → y.index i=x.index i
  source : y.index 12=x.index 12+stride init
  upper : y.index 13=x.index 13+4
  lower : y.index 14=x.index 14+4
  count : y.index 15=x.index 15+1
  mask : y.index 17=x.index 17+1
  field : y.field=x.field
  result : y.result=x.result
  outside : ∀i,i<x.index 13 ∨ x.index 13+4≤i → y.value i=x.value i
  plus : value y (x.index 13)=applyTo init on true (value x (x.index 12)) (value x (x.index 13))
  minus : value y (x.index 14)=applyTo init on false (value x (x.index 12)) (value x (x.index 14))

omit [IntModule P] in
theorem tmpIndex (x : Ctrl F P) (init : Bool) (i : Nat) (h : i≠19) :
    (tmp x init).index i=x.index i := by
  cases init
  · exact set_ne _ _ h
  rfl

variable [Field F] [DecidableEq F] [LE P] [DecidableLE P]

theorem selectRun (sc : Scalars P) (u : Input F P)
    (lo : x.index 12+2≤x.index 13) (e : x.index 14=x.index 13+2)
    (zero : x.index 20=0)
    (yes : init=true → on=true)
    (bit : init=false → x.index (x.index 17)=on.toNat) :
    ∃ y,Runs sc u (select init) x y 15 ∧ Pair (tmp x init) y init on := by
  cases init with
  | true =>
    rw [yes rfl]
    obtain ⟨y,p,h⟩ := pairRun sc u true true lo e
    exact ⟨y,p.mono (by decide),h⟩
  | false =>
    let m := tmp x false
    have a : Runs sc u (block [.get 19 17]) x m 1 := straight sc u x _
    obtain ⟨y,p,h⟩ := pairRun (x:=m) sc u false on lo e
    refine ⟨y,?_,h⟩
    have v : m.index 19=on.toNat := (set_eq _ _ _).trans (bit rfl)
    have z : m.index 20=0 := zero
    cases on
    · exact (a.seq (Runs.yes (d:=.le 19 20) (by rw [test,v,z];decide) p (pair false true))).mono (by decide)
    exact a.seq (Runs.no (d:=.le 19 20) (by rw [test,v,z];decide) p (pair false false))

theorem bodyRun (sc : Scalars P) (u : Input F P)
    (lo : x.index 12+2≤x.index 13) (e : x.index 14=x.index 13+2)
    (zero : x.index 20=0)
    (yes : init=true → on=true)
    (bit : init=false → x.index (x.index 17)=on.toNat) :
    ∃ y,Runs sc u (body init) x y 23 ∧ Applied x y init on := by
  obtain ⟨m,p,h⟩ := selectRun sc u lo e zero yes bit
  let y := after sc m (advance init)
  have tail : Runs sc u (block (advance init)) m y 8 :=
    (straight sc u m _).mono (by cases init <;> decide)
  have ix (i : Nat) (hi : i<12 ∨ 14<i) (ne : i≠19) :=
    (h.ix i hi).trans (tmpIndex x init i ne)
  have r := h.source
  have d := h.upper
  have b := h.lower
  rw [tmpIndex _ _ _ (by decide)] at r d b
  have same : y.value=m.value := by cases init <;> rfl
  have source : (tmp x init).value=x.value := by cases init <;> rfl
  refine ⟨y,p.seq tail,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi;unfold fixed at hi
    rw [←ix i (by omega) (by omega)]
    cases init <;> simp only [y,advance,List.cons_append,List.nil_append,Bool.false_eq_true,↓reduceIte,after,act] <;>
      repeat rw [set_ne _ _ (by omega)]
  · cases init <;> simp [y,advance,after,act,setI,put,r,stride]
  · cases init <;> simp [y,advance,after,act,setI,put,d]
  · cases init <;> simp [y,advance,after,act,setI,put,b]
  · cases init <;> simp [y,advance,after,act,setI,put,ix 15 (by decide) (by decide)]
  · cases init <;> simp [y,advance,after,act,setI,put,ix 17 (by decide) (by decide)]
  · cases init <;> exact h.field
  · cases init <;> exact h.result
  · intro i hi
    rw [same,←source]
    exact h.outside _ (by rw [tmpIndex _ _ _ (by decide)];exact hi)
  · have a := h.plus
    simp only [tmpIndex x init 12 (by decide),tmpIndex x init 13 (by decide),value,source] at a
    simp only [value,same];exact a
  have a := h.minus
  simp only [tmpIndex x init 12 (by decide),tmpIndex x init 14 (by decide),value,source] at a
  simp only [value,same];exact a

#print axioms bodyRun
end Cache
end PortGauge

