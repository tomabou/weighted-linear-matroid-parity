import PortEpochLocalScratch
/-! A signed trit uses two native comparisons and at most two raw writes. -/

namespace PortEpoch.Physical.Reader
open Lean.Grind ParityCode ParityPrice ParityMachine
open PortChart hiding physical
open PortBill (physical)
open PeelArray (Block)
open PortChart.Exit (Harvest)
open ParityBud (ends)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 360000
set_option maxRecDepth 7000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P}
  {i j k r N n A B T R g q p : Nat} {L M : List Nat}

variable {p₀ : P}

theorem Print.plain (h : Print x y L 128 128) : Print x y L A B :=
  ⟨h.toSame,fun _ e f _ t=>h.keep _ e f (by omega) t,h.put,h.len,h.endAt⟩

def sendPair (i j : Nat) := push i ;;ₚ push j

theorem sendRun (sc : Scalars P) (u : Input F P) (i j : Nat) (lo : 128≤x.index 23)
    (jl : j<128) (j2 : j≠22) (j3 : j≠23) :
    ∃ y, Runs sc u (sendPair i j) x y 6 ∧ Print x y [x.index i,x.index j] 128 128 ∧
      y.value=x.value := by
  obtain ⟨y,r,t,e⟩:=pushRun sc u i lo
  obtain ⟨z,s,b,f⟩:=pushRun sc u j (x:=y) (by rw [t.endAt];omega)
  rw [t.low lo j jl j2 j3 (.inl jl)] at b
  exact ⟨_,r.seq s,t.join b lo,f.trans e⟩

structure Row (sc : Scalars P) (x : Ctrl F P) (n : Nat) (p : P) : Prop where
  cnt : x.index 30=n
  line : x.index 32=2*n
  cur : x.value 10=p
  weight : x.value 11=tag sc n

def line : List Atom := [.dec 30,.dec 32,.dec 32,.mov 33 32,.inc 33]
def shrink : List Atom := [
  .half (.reg 11) (.reg 11),.half (.reg 11) (.reg 11),.half (.reg 11) (.reg 11),
  .half (.reg 11) (.reg 11),.half (.reg 11) (.reg 11)]
def signs : List Atom := [.subW (.reg 14) (.reg 11) (.reg 11),
  .subW (.reg 12) (.reg 14) (.reg 11),.addW (.reg 13) (.reg 11) (.reg 11)]
def reduce := block line ;;ₚ block shrink ;;ₚ block signs

structure Down (sc : Scalars P) (x : Ctrl F P) (n : Nat) (p : P) : Prop extends Row sc x n p where
  succ : x.index 33=2*n+1
  neg : x.value 12= -tag sc n
  dbl : x.value 13=tag sc n+tag sc n

theorem lineRun (u : Input F P) (h : Row sc x (n+1) p₀) :
    ∃ y, Runs sc u (block line) x y 5 ∧ Print x y [] 30 34 ∧
      y.index 30=n ∧ y.index 32=2*n ∧ y.index 33=2*n+1 ∧ y.value=x.value := by
  have second : x.index 32-1-1=2*n := by rw [h.line];omega
  refine ⟨_,straight sc u x line,localsOnly sc x line (by decide),?_,second,congrArg (·+1) second,rfl⟩
  change x.index 30-1=_
  rw [h.cnt];omega

theorem shrinkRun (u : Input F P) (hw : x.value 11=tag sc (n+1)) :
    ∃ y, Runs sc u (block shrink) x y 5 ∧ Print x y [] 30 34 ∧
      y.index=x.index ∧ y.value 11=tag sc n ∧ y.value 10=x.value 10 := by
  refine ⟨_,straight sc u x shrink,localsOnly sc x shrink (by decide),rfl,?_,rfl⟩
  change strip sc (x.value 11)=_
  rw [hw,strips]

theorem signRun (u : Input F P) (h : Row sc x n p₀) (su : x.index 33=2*n+1) :
    ∃ y, Runs sc u (block signs) x y 3 ∧ Print x y [] 30 34 ∧ Down sc y n p₀ := by
  refine ⟨_,straight sc u x signs,localsOnly sc x signs (by decide),
    ⟨⟨h.cnt,h.line,h.cur,h.weight⟩,su,?_,congrArg (fun v=>v+v) h.weight⟩⟩
  change x.value 11-x.value 11-x.value 11=_
  rw [h.weight];grind only

theorem reduceRun (u : Input F P) (h : Row sc x (n+1) p₀) (lo : 128≤x.index 23) :
    ∃ y, Runs sc u reduce x y 13 ∧ Print x y [] 30 34 ∧ Down sc y n p₀ := by
  obtain ⟨v,a,p,n',s,k,e⟩:=lineRun u h
  obtain ⟨w,b,q,i,m,l⟩:=shrinkRun (sc:=sc) (n:=n) (x:=v) u (by rw [e];exact h.weight)
  have row : Row sc w n p₀:=⟨by rw [i,n'],by rw [i,s],by rw [l,e,h.cur],m⟩
  obtain ⟨y,c,r,f⟩:=signRun u row (by rw [i,k])
  exact ⟨_,a.seq (b.seq c), (p.join q lo).join r lo, f⟩

def adjust (pos : Bool) : Atom :=
  if pos then .subW (.reg 10) (.reg 10) (.reg 13) else .addW (.reg 10) (.reg 10) (.reg 13)
def changeBy (pos : Bool) (p v : P) := if pos then p-(v+v) else p+(v+v)
def takePair (pos : Bool) := block [adjust pos] ;;ₚ sendPair 32 33

theorem takeRun (u : Input F P) (h : Down sc x n p₀) (lo : 128≤x.index 23) (pos : Bool) :
    ∃ y, Runs sc u (takePair pos) x y 7 ∧ Print x y [2*n,2*n+1] 30 34 ∧
      Row sc y n (changeBy pos p₀ (tag sc n)) := by
  let a:=setV x 10 (changeBy pos (x.value 10) (x.value 11))
  have ra : Runs sc u (block [adjust pos]) x a 1 := by
    have g := straight sc u x [adjust pos]
    cases pos <;> simp only [adjust,↓reduceIte,Bool.false_eq_true,after,act,Adr.atReg,h.dbl,←h.weight] at g <;>
      exact g
  have same : Print x a [] 30 34 := localV x (i:=10) (by decide) _
  obtain ⟨z,r,b,f⟩:=sendRun sc u 32 33 (x:=a) lo (by decide) (by decide) (by decide)
  have prior := b.low lo
  have l : a.index 32=2*n := h.line
  have k : a.index 33=2*n+1 := h.succ
  rw [l,k] at b
  refine ⟨z,ra.seq r,same.join b.plain lo,
    (prior 30 (by decide) (by decide) (by decide) (by decide)).trans h.cnt,
    (prior 32 (by decide) (by decide) (by decide) (by decide)).trans h.line,?_,?_⟩
  · rw [f]
    change changeBy pos (x.value 10) (x.value 11)=_
    rw [h.cur,h.weight]
  · rw [f];exact h.weight

#print axioms reduceRun
#print axioms takeRun

end PortEpoch.Physical.Reader

