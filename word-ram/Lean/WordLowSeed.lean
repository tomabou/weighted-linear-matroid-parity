import WordLowSchedule
namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {P F : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {X Y : Lex P}
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}

namespace Seed
open PortController (span totalColumns)
open SinglePortStart PortEvent PortPivot
open PortChart (Job)
open ParityPriceDigits (count)
variable {J : Job F P} {T : TensorBlocks.Table} {y : Ctrl F P}

def sign (J : Job F P) (i : Nat) : Int := if i ∈ (phase2 J.u J.d).B then -1 else 1
def raw (J : Job F P) (i : Nat) := i/2 < ParityPriceDigits.count J.u
instance (J : Job F P) (i : Nat) : Decidable (raw J i) := by unfold raw;infer_instance

def swung (J : Job F P) (i : Nat) : Int :=
  if raw J i then
    if PortPivot.started J.u J.x (PortLaunch.stamp J) (i/2) then
      if i=PortPivot.lead J.u (i/2) then 1 else -1
    else 0
  else if i%2=0 then 1 else -1

def base (J : Job F P) (i : Nat) : Int :=
  sign J i * (if raw J i then 2-2*swung J i else 2)
def edge (J : Job F P) (i : Nat) : Int :=
  sign J i * (if raw J i then 2*swung J i else 0)
def delta (J : Job F P) (i : Nat) : Int := sign J i * swung J i

def gate (J : Job F P) (i : Nat) := ParityPriceDigits.count J.u+PortPivot.gate J.u (i/2)
def up (J : Job F P) := ParityPriceDigits.count J.u+J.d.top
def down (J : Job F P) := ParityPriceDigits.count J.u+J.d.mate
def unit (i l : Nat) : Int := if l=i then 1 else 0
def bid (J : Job F P) (l : Nat) := 2*unit J.d.line l - unit (up J) l - unit (down J) l
def result (J : Job F P) (i l : Nat) :=
  base J i * unit (i/2) l + edge J i * unit (gate J i) l + delta J i * bid J l

theorem edge_bound (J : Job F P) (i : Nat) : gate J i < grand J.u := by
  have ok : PortPivot.gate J.u (i/2)<J.u.m := by
    have h := last_spec (Live J.u (i/2)) J.u.m
    unfold PortPivot.gate PortPivot.sender
    cases e : PortPivot.last (Live J.u (i/2)) J.u.m with
    | none => exact J.legal.1
    | some r => rw [e] at h;exact h.1
  unfold gate grand;omega

theorem bid_tag (J : Job F P) :
    Tagged J.sc (List.range (grand J.u)) (PortLaunch.stamp J) (bid J) := by
  have ll : J.d.line < grand J.u := by have := J.offer.line;unfold grand;omega
  have lt : up J < grand J.u := by have := J.offer.row;unfold up grand;omega
  have lb : down J < grand J.u := by have := J.offer.col;unfold down grand;omega
  have v := joined (joined (pair32 (D:=J) ll) (negative (pair32 (D:=J) lt)))
    (joined (pair32 (D:=J) ll) (negative (pair32 (D:=J) lb)))
  have eq : PortLaunch.stamp J + PortLaunch.stamp J =
      pairPrice J.x J.d.line + -pairPrice J.x (up J) +
      (pairPrice J.x J.d.line + -pairPrice J.x (down J)) := by
    rw [PortLaunch.stamp,clock_eq]
    unfold gap up down;grind only
  unfold Tagged
  rw [eq]
  have e : bid J=fun i=>PortLaunch.mark J.d.line 1 i + -PortLaunch.mark (up J) 1 i +
      (PortLaunch.mark J.d.line 1 i + -PortLaunch.mark (down J) 1 i) := by
    funext i;unfold bid unit PortLaunch.mark;omega
  rw [e];exact v

theorem pair_tag (m : i<grand J.u) :
    Tagged J.sc (List.range (grand J.u)) (pairPrice J.x i) (fun j=>2*unit i j) := by
  have t := pair32 (D:=J) m
  have eq : (fun j=>2*unit i j)=(fun j=>PortLaunch.mark i 1 j+PortLaunch.mark i 1 j) := by
    funext j;unfold unit PortLaunch.mark;omega
  rw [eq];exact joined t t

theorem minusTag {ls : List Nat} (p : Tagged sc ls X α) :
    Tagged sc ls (-X) (fun j=> -α j) := by
  have t := negative p
  rw [show -(X+X)= -X+ -X by grind only] at t
  exact t

theorem addTag {ls : List Nat} (p : Tagged sc ls X α) (q : Tagged sc ls Y β) :
    Tagged sc ls (X+Y) (fun j=>α j+β j) := by
  have t := joined p q
  rw [show X+X+(Y+Y)=X+Y+(X+Y) by grind only] at t
  exact t

theorem subTag {ls : List Nat} (p : Tagged sc ls X α) (q : Tagged sc ls Y β) :
    Tagged sc ls (X-Y) (fun j=>α j-β j) := by
  rw [show X-Y=X+ -Y by grind only]
  simpa only [Int.sub_eq_add_neg] using addTag p (minusTag q)

def moveDigit (J : Job F P) (i l : Nat) :=
  (if raw J i then 2-2*swung J i else 2)*unit (i/2) l+
  (if raw J i then 2*swung J i else 0)*unit (gate J i) l+
  swung J i*bid J l

theorem moveTag (m : i<span J.u) :
    Tagged J.sc (List.range (grand J.u))
      (atPrice J.u J.x (PortLaunch.stamp J) i) (moveDigit J i) := by
  have vp := pair_tag (J:=J) (i:=i/2) (by have := totalColumns J.u J.even;omega)
  have time := bid_tag J
  by_cases localKey : raw J i
  · have vq := pair_tag (J:=J) (edge_bound J i)
    have vg := subTag vp vq
    have vs := subTag time vg
    change Tagged _ _ (PortLaunch.stamp J-PortEvent.gap J.u J.x (PortPivot.gate J.u (i/2)) (i/2)) _ at vs
    have leadVal := addTag vp vs
    have trailVal := subTag vp vs
    have lt : i/2<ParityPriceDigits.count J.u := localKey
    simp only [atPrice,lt,ite_true,leadCost,trailCost,PortPivot.shift]
    by_cases on : PortPivot.started J.u J.x (PortLaunch.stamp J) (i/2)
    · rw [ite_eq_left on]
      split
      next eq =>
        have e : moveDigit J i = fun l=>2*unit (i/2) l+(bid J l-(2*unit (i/2) l-2*unit (gate J i) l)) := by
          funext l; simp only [moveDigit,swung,localKey,ite_true,on,ite_eq_left eq];omega
        rw [e];exact leadVal
      next ne =>
        have e : moveDigit J i = fun l=>2*unit (i/2) l-(bid J l-(2*unit (i/2) l-2*unit (gate J i) l)) := by
          funext l;simp only [moveDigit,swung,localKey,ite_true,on,ne,ite_false];omega
        rw [e];exact trailVal
    rw [ite_eq_right on]
    have e : moveDigit J i=fun l=>2*unit (i/2) l := by
      funext l;simp only [moveDigit,swung,localKey,ite_true,on,ite_false];omega
    rw [e]
    split <;> simpa only [show pairPrice J.x (i/2)+0=pairPrice J.x (i/2) by grind only,
      show pairPrice J.x (i/2)-0=pairPrice J.x (i/2) by grind only] using vp
  have lt : ¬i/2<ParityPriceDigits.count J.u := localKey
  simp only [atPrice,lt,ite_false]
  split
  next eq =>
    have e : moveDigit J i=fun l=>2*unit (i/2) l+bid J l := by
      funext l;simp only [moveDigit,swung,localKey,ite_false,eq,ite_true];omega
    rw [e];exact addTag vp time
  next ne =>
    have e : moveDigit J i=fun l=>2*unit (i/2) l-bid J l := by
      funext l;simp only [moveDigit,swung,localKey,ite_false,ne];omega
    rw [e];exact subTag vp time

theorem atResult (m : i<span J.u) :
    Tagged J.sc (List.range (grand J.u))
      (resumeH J.u J.sc J.x J.d i) (result J i) := by
  have v := moveTag (J:=J) m
  unfold resumeH
  split
  next yes =>
    have e : result J i=fun l=> -moveDigit J i l := by
      funext l; simp only [result,base,edge,delta,sign,yes,ite_true,moveDigit,Int.mul_assoc];omega
    rw [e];exact minusTag v
  next no =>
    have e : result J i=moveDigit J i := by
      funext l; simp only [result,base,edge,delta,sign,no,ite_false,moveDigit,Int.one_mul]
    rw [e];exact v

theorem small (J : Job F P) (i : Nat) :
    -4≤base J i ∧ base J i≤4 ∧ -2≤edge J i ∧ edge J i≤2 ∧ -1≤delta J i ∧ delta J i≤1 := by
  have sw : -1≤swung J i ∧ swung J i≤1 := by unfold swung;repeat' first|split|decide
  unfold base edge delta sign
  split <;> split <;> omega

theorem resultSmall (J : Job F P) (i l : Nat) : -8≤result J i l ∧ result J i l≤8 := by
  have p := small J i
  have t : -2≤bid J l ∧ bid J l ≤2 := by unfold bid unit;repeat' first | split | omega
  have d : -2≤delta J i*bid J l ∧ delta J i*bid J l≤2 := by
    have ds : delta J i= -1 ∨ delta J i=0 ∨ delta J i=1 := by omega
    rcases ds with e|e|e <;> rw [e] <;>omega
  unfold result unit;split <;>split <;>omega

open PortChart.Exit.Reopen.Gauge.Word (pad lowCode)

theorem clearEnd (m : i<span J.u) (l : Nat) (lmt : grand J.u≤l) : result J i l = 0 := by
  have ll : J.d.line < grand J.u := by have := J.offer.line;unfold grand;omega
  have lt : up J < grand J.u := by have := J.offer.row;unfold up grand;omega
  have lb : down J < grand J.u := by have := J.offer.col;unfold down grand;omega
  have lg := edge_bound J i
  have := totalColumns J.u J.even
  simp [result,bid,unit,show l≠i/2 by omega,show l≠gate J i by omega,
    show l≠J.d.line by omega,show l≠up J by omega,show l≠down J by omega]

theorem shadow (m : i<span J.u) :
    Reopen.Gauge.Word.Shadow J.sc (grand J.u) (resumeH J.u J.sc J.x J.d i) (result J i) := by
  have code := lowCode (grand J.u) (result J i)
  have eq : pad (grand J.u) (result J i)=result J i := by
    funext l;unfold pad;split
    · rfl
    · exact (clearEnd m l (by omega)).symm
  rw [eq] at code
  exact ⟨_,atResult m,code⟩

#print axioms shadow
end Seed
end WordRAM.Native.Low32
