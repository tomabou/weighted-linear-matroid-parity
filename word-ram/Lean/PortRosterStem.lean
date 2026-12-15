import PortRosterPair
import PortRosterHistory
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Decode the side of a physical predecessor from the persistent bank.
The predecessor pointer is data; its side is not an input or an oracle. -/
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


namespace Stem
open Merge (Safe)
open Roles (Notice leftClass rightClass)
variable {r : Roster} {p q : Nat}

def pick (t : Table) (a b : Nat) :=
  event t a (leftClass true) ;;ₚ event t b (rightClass true)

def orient (t : Table) (row : Bool) := if row then pick t 22 23 else pick t 23 22

def active (r : Roster) (i j : Nat) (same : Bool) :=
  if same then (Notice.mk true i j).apply r else (Notice.mk true j i).apply r

def inspect (t : Table) :=
  prep t ;;ₚ block [.mov 13 24,.dec 13] ;;ₚ prepare ;;ₚ
    choose (fun s=>orient t (Slot.rows false s))

def rank (N : Nat) := 2*fee N+49*N+40

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P}


theorem pickRun (sc : Scalars P) (h : Layout t u x) (v : Encoded t u r x)
    (l : 22≤p) (l' : 22≤q) (m : q≤49)
    (a : x.index p=i) (b : x.index q=j) (hi : i<64*u.n) (hj : j<64*u.n) :
    ∃ y, Runs sc u (pick t p q) x y (2*fee (64*u.n)) ∧ Safe t u x y ∧
      Encoded t u ((Notice.mk true i j).apply r) y := by
  obtain ⟨w,g,f,k⟩ := Roles.single sc (leftClass true) h v l a hi
  obtain ⟨y,d,z,e⟩ := Roles.single sc (rightClass true) (f.frame.layout h) k l'
    ((f.frame.arg l' m).trans b) hj
  exact ⟨y,(g.seq d).mono (by omega),f.trans z,e⟩

theorem orientRun (sc : Scalars P) (h : Layout t u x) (v : Encoded t u r x)
    (a : x.index 22=i) (b : x.index 23=j) (hi : i<64*u.n) (hj : j<64*u.n) (side : Bool) :
    ∃ y, Runs sc u (orient t side) x y (2*fee (64*u.n)) ∧ Safe t u x y ∧
      Encoded t u (active r i j side) y := by
  cases side with
  | false => exact pickRun sc h v (by decide) (by decide) (by decide) b a hj hi
  | true => exact pickRun sc h v (by decide) (by decide) (by decide) a b hi hj

theorem inspectRun (sc : Scalars P) (h : Layout t u x) (v : Encoded t u r x)
    (a : x.index 22=i) (b : x.index 23=j) (hi : i<64*u.n) (hj : j<64*u.n)
    (m : x.index 24=p+1) (hp : p<64*u.n) :
    ∃ y, Runs sc u (inspect t) x y (rank (64*u.n)) ∧ Safe t u x y ∧
      Encoded t u (active r i j (Slot.rows false (r p))) y := by
  obtain ⟨w,s,g,f⟩ := prepRun sc h
  let z := setI (setI w 13 (w.index 24)) 13 (w.index 24-1)
  have mov : Runs sc u (block [.mov 13 24,.dec 13]) w z 2 :=
    straight sc u w [.mov 13 24,.dec 13]
  have k : Untouched x z 10 21 := by
    refine ⟨?_,g.field,g.val,g.res⟩
    intro l low
    unfold z
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega)]
    exact g.same l low
  have key : Keys z := ⟨f.zero,f.one,f.two,f.three⟩
  have got : z.index 13=p := by
    change w.index 24-1=p
    rw [g.same _ (by decide),m];rfl
  obtain ⟨l,d,fixed,keys,_,e⟩ := prepareRun sc (v.scratch k) key f.memory got hp
  have keep : Untouched x l 10 21 :=
    ⟨fun i w=>(fixed.same _ (by omega) (by omega) (by omega)).trans (k.same i w),
      fixed.field.trans k.field,fixed.val.trans k.val,fixed.res.trans k.res⟩
  have safe : Safe t u x l := ⟨fun i lo _=>keep.same i lo,keep.field,keep.val,keep.res⟩
  obtain ⟨y,op,Y,data⟩ := orientRun sc (safe.frame.layout h) (v.scratch keep)
    ((keep.same _ (by decide)).trans a) ((keep.same _ (by decide)).trans b) hi hj
    (Slot.rows false (r p))
  have f' : Runs sc u (orient t (Slot.rows false (Slot.ofCode (l.index 19)))) l y
      (2*fee (64*u.n)) := by rw [e,Slot.decode];exact op
  have rr := chooseRun (f:=fun c=>orient t (Slot.rows false c)) keys f'
  exact ⟨y,(s.seq (mov.seq (d.seq rr))).mono (by unfold rank;omega),safe.trans Y,data⟩

#print axioms inspectRun
end Stem
end PortRoster
