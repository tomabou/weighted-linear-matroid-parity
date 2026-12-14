import PortRosterEvent
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! A one-way merge cursor over one of the compacted launch lists.
No indirect read occurs at the exclusive end. The payload is sorted
because of the physical bitmap compactor, not a hypothesis about the
iteration order used by the mathematical initialization. -/
namespace PortRoster
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud PortPivot
open PortEvent hiding flags
open ParityPriceDigits (count)
open TensorBlocks (Table)
open StencilPort (header)
open StencilStartup (directory)
open StencilRelink (Buffer)
open PortChart.Replay (Untouched jumped hop hopRun)
set_option maxHeartbeats 480000
set_option maxRecDepth 5000

variable {F P : Type} {u : Input F P} {x y z : Ctrl F P} {t : Table}
variable {R C : List Nat} {N i j : Nat}

namespace Merge
open PeelArray (Block)
variable {d stop p e lo hi : Nat} {a b : Nat → Nat}

def bag (N i : Nat) (R : List Nat) :=
  (List.range' i (N-i)).filter (fun j=>decide (j∈R))

theorem bagStart (N : Nat) (R : List Nat) : bag N 0 R=PortBitmap.order N R := by
  simp [bag,PortBitmap.order,List.range_eq_range']

theorem bagStep (hi : i<N) (R : List Nat) :
    bag N i R = if i∈R then i::bag N (i+1) R else bag N (i+1) R := by
  unfold bag
  rw [show N-i=N-(i+1)+1 by omega,List.range'_succ,List.filter_cons]
  simp only [decide_eq_true_eq]

theorem above (h : j∈bag N (i+1) R) : i<j := by
  obtain ⟨k,_,e⟩ := List.mem_range'.mp (List.mem_filter.mp h).1
  rw [e];omega

structure Tail (a : Nat → Nat) (lo hi p e N i : Nat) (R : List Nat) : Prop where
  low : lo≤p
  top : e≤hi
  len : p+(bag N i R).length=e
  data : Block a p (bag N i R)

theorem Tail.copy (t : Tail a lo hi p e N i R)
    (f : ∀ k, lo≤k → k<hi → b k=a k) : Tail b lo hi p e N i R := by
  have := t.low
  have := t.top
  have := t.len
  exact ⟨t.low,t.top,t.len,t.data.copy (fun k hk h=>f k (by omega) (by omega))⟩

def miss := block [.lit 19 0]
def hit (d : Nat) := block [.inc d,.lit 19 1]
def take (d stop : Nat) :=
  fork (.le stop d) miss (block [.get 19 d] ;;ₚ fork (.le 19 15) (hit d) miss)

structure Shift (x y : Ctrl F P) (d : Nat) : Prop where
  keep : ∀ k, k≠19 → k≠d → y.index k=x.index k
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

def indicator (R : List Nat) (i : Nat) := if i∈R then 1 else 0

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P}

theorem takeRun (sc : Scalars P) (u : Input F P) (a : x.index 15=i)
    (h : Tail x.index lo hi (x.index d) (x.index stop) N i R)
    (lt : i<N) (nd : d≠19) :
    ∃ y, Runs sc u (take d stop) x y 7 ∧ Shift x y d ∧
      Tail x.index lo hi (y.index d) (x.index stop) N (i+1) R ∧
      y.index 19=indicator R i := by
  have len := h.len
  have data := h.data
  rw [bagStep lt] at len data
  let v := setI x 19 (x.index (x.index d))
  have p : Runs sc u (block [.get 19 d]) x v 1 := straight sc u x _
  by_cases m : i∈R
  · rw [if_pos m,List.length_cons] at len
    rw [if_pos m,Block] at data
    have t : ¬test x (.le stop d) := by rw [test];omega
    have q : test v (.le 19 15) := by
      change x.index (x.index d)≤x.index 15
      rw [a,data.1];omega
    have g := Runs.no t (p.seq (Runs.yes q (straight sc u v [.inc d,.lit 19 1]) miss)) miss
    let y := after sc v [.inc d,.lit 19 1]
    have step : y.index d=x.index d+1 := by
      change (setI (setI v d (v.index d+1)) 19 1).index d=_
      rw [set_ne _ _ nd,set_eq];unfold v;rw [set_ne _ _ nd]
    refine ⟨y,g.mono (by change 1+(2+1)+2≤7;decide),⟨?_,rfl,rfl,rfl⟩,?_,?_⟩
    · intro k f l
      simp only [y,v,after,act,key,if_neg f,if_neg l]
    · rw [step]
      exact ⟨Nat.le.step h.low,h.top,by omega,data.2⟩
    rw [indicator,if_pos m];rfl
  rw [if_neg m] at len data
  have rest : Tail x.index lo hi (x.index d) (x.index stop) N (i+1) R :=
    ⟨h.low,h.top,len,data⟩
  by_cases empty : x.index stop≤x.index d
  · let y := setI x 19 0
    have g := Runs.yes (d:=.le stop d) empty (straight sc u x [.lit 19 0])
      (block [.get 19 d] ;;ₚ fork (.le 19 15) (hit d) miss)
    refine ⟨y,g.mono (by decide),⟨fun _ f _=>set_ne _ _ f,rfl,rfl,rfl⟩,?_,?_⟩
    · unfold y;rw [set_ne _ _ nd];exact rest
    rw [indicator,if_neg m];rfl
  have strict : i<x.index (x.index d) := by
    cases eq : bag N (i+1) R with
    | nil => rw [eq,List.length_nil] at len;omega
    | cons j js =>
      rw [eq,Block] at data
      rw [data.1]
      exact above (R:=R) (N:=N) (by rw [eq];exact List.mem_cons_self)
  have q : ¬test v (.le 19 15) := by
    change ¬x.index (x.index d)≤x.index 15
    rw [a];omega
  let y := setI v 19 0
  have g := Runs.no (d:=.le stop d) empty (p.seq
    (Runs.no q (straight sc u v [.lit 19 0]) (hit d))) miss
  refine ⟨y,g.mono (by decide),⟨?_,rfl,rfl,rfl⟩,?_,?_⟩
  · intro k f _;unfold y v;rw [set_ne _ _ f,set_ne _ _ f]
  · unfold y v;rw [set_ne _ _ nd,set_ne _ _ nd];exact rest
  rw [indicator,if_neg m];rfl

#print axioms takeRun
end Merge
end PortRoster
