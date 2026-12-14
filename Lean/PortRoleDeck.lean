import PortClockPost

/-! Stable role memory. It is wholly outside the sorting, heap and
calendar buffers and wholly below the first clone. Ordinary slots
survive between activation, matrix and deadline programs. -/
namespace PortRole
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortChart.Replay (Untouched hop jumped hopRun)
open TensorBlocks (Table)
open PortRoster (Roster Encoded Layout)
open PortClockShift (code)
open PortScanArena (Arena Protected)
open PortFreshBank (Space)
open StencilPort (header)
open ParityGuard (Role)
open ForestLine.Executable (Book Desk Frontline)
set_option maxHeartbeats 1500000
set_option maxRecDepth 6400
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z w v : Ctrl F P} {u : Input F P} {t : Table}
  {N T n R i j k b l p q : Nat} {s : Book P} {a : Desk F P} {f : Frontline F P}
def bank (n R : Nat) := R+280*physical n

structure Safe (n R : Nat) (x y : Ctrl F P) : Prop where
  keep : ∀ i, i<10 ∨ 37<i → i<bank n R ∨ bank n R+physical n≤i → y.index i=x.index i
  val : y.value=x.value
  field : y.field=x.field
  res : y.result=x.result

def Words (n R : Nat) (x : Ctrl F P) (a : Desk F P) :=
  ∀ i∈a.shelf.axes, x.index (bank n R+i)=code (a.s.g.role i)

def Same (n R : Nat) (x y : Ctrl F P) :=
  ∀ i,bank n R≤i → i<bank n R+physical n → y.index i=x.index i

theorem Words.copy (h : Words n R x a) (keep : Same n R x y)
    (active : ∀ i∈a.shelf.axes, i<physical n) : Words n R y a := by
  intro i m
  rw [keep _ (by omega) (by have := active i m;omega)]
  exact h i m

theorem Same.ofStays (h : PortScanArena.Stays n R x y) : Same n R x y := by
  intro i lo up
  unfold bank at *
  exact h i (by unfold PortScanArena.mark;omega) (by unfold PortScanArena.dynamic;omega)

theorem Safe.join (h : Safe n R x y) (g : Safe n R y z) : Safe n R x z :=
  ⟨fun i m n =>(g.keep i m n).trans (h.keep i m n),g.val.trans h.val,
    g.field.trans h.field,g.res.trans h.res⟩

theorem Safe.protect (h : Safe u.n R x y) (wide : 128≤header t) :
    Protected t u R x y := by
  have bounds := PortScanArena.band u.n R
  refine ⟨fun i low _ hi => h.keep i (by omega) (by unfold bank;omega),
    fun i _=>congrFun h.field i,fun i _ _=>congrFun h.val i,h.res⟩

theorem Safe.step (h : Safe n R x y) (low : 128≤R) :
    PortClockShift.pair y=PortClockShift.pair x := by
  unfold PortClockShift.pair
  rw [h.keep _ (by decide) (by unfold bank;omega),h.keep _ (by decide) (by unfold bank;omega)]

theorem Safe.static (h : Safe n R x y) (low : 128≤R) :
    ∀ i, R≤i → i<R+280*physical n → y.index i=x.index i :=
  fun i lo hi=>h.keep i (by omega) (by unfold bank;omega)

open PortRecordStart (classAt ReadAt classify classifyRun seated seat decode)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {B : Nat} {r : Roster}
theorem upperStep (sc : Scalars P) (u : Input F P) (h : ReadAt x y B T i r)
    (lt : i<n) (endAt : x.index 35=2*n) (lo : 103≤T) (hi : T+2*n≤B)
    (sides : ∀ j,j<2*n → x.index (T+j)=(r j).code) :
    ¬test y (.le 35 15) ∧ ∃ z, Runs sc u classify y z 17 ∧ ReadAt x z B T (i+1) r := by
  have live (j : Nat) (l : j<2*n) : y.index (T+j)=(r j).code :=
    (h.frame.keep _ (by omega) (by omega)).trans (sides j l)
  obtain ⟨z,c,e,q,a,b⟩ := classifyRun sc u h.toOffset lo (by omega)
    (live (2*i) (by omega)) (live (2*i+1) (by omega))
  refine ⟨by rw [test,h.cursor,h.frame.keep 35 (by decide) (by omega),endAt];omega,z,c,
    q,?_,?_⟩
  · rw [Nat.mul_succ,←Nat.add_assoc B]
    exact h.frame.join e (by omega) (by omega)
  intro j m
  rcases Nat.lt_or_ge j (2*i) with l|l
  · exact (e.keep _ (by omega) (by omega)).trans (h.done j l)
  rcases (by omega : j=2*i ∨ j=2*i+1) with rfl|rfl
  · exact a
  exact b

theorem upper (sc : Scalars P) (u : Input F P)
    (a : x.index 36=B) (b : x.index 37=T) (d : x.index 35=2*n)
    (lo : 103≤T) (hi : T+2*n≤B)
    (sides : ∀ j,j<2*n → x.index (T+j)=(r j).code) :
    ∃ y, Runs sc u decode x y (19*n+5) ∧ ReadAt x y B T n r := by
  obtain ⟨y,g,h⟩ := iterate (sc:=sc) (u:=u) (n:=n) (d:=.le 35 15) (body:=classify)
    (k:=17) (fun i y=>ReadAt x y B T i r) (seated sc r a b)
    (fun _ l _ s => upperStep sc u s l d lo hi sides)
    (fun _ s => by rw [test,s.cursor,s.frame.keep 35 (by decide) (by omega),d];omega)
  exact ⟨y,((straight sc u x seat).seq g).mono (by change 4+_≤_;omega),h⟩

#print axioms Words.copy
#print axioms Same.ofStays
#print axioms Safe.join
#print axioms Safe.protect
#print axioms Safe.step
#print axioms Safe.static
#print axioms upperStep
#print axioms upper

end PortRole
