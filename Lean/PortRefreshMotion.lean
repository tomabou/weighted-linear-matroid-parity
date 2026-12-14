import PortRefreshRelocate
import PortRefreshAdjust

/-! Integrate the real capacity choice and all charge updates with a
full-domain raw-label sweep; the answer is another executable Plan. -/
namespace PortSignedCap
open Lean.Grind ParityPrice ParityCode ParityMachine
open PortChart hiding key choose
open PortDeadlineMerge (key cell)
open PortChart.PriceBank (regs)
set_option maxHeartbeats 5200000
set_option maxRecDepth 6600
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] [OrderedAdd P] {sc : Scalars P} {u : Input F P}
  {x : Ctrl F P}

open PortChart.Exit (Books Network Ports)
open ForestLine.Executable (Desk)
variable {w : Books P} {a : Desk F P} {mark : Nat→Option Nat}
  {n R : Nat} {slot : Nat→Nat} {δ : Lex P}
open TensorBlocks (Table)
open StencilPort (header)
open PortRoster (Roster)
open PortRefresh (Plan Prices Resident ClockFrame)
open PortLaunch.Records (ptr)
variable {t : Table} {y z : Ctrl F P} {r : Roster}

/-- The scratch stream may occupy only the signed-cap workspace. Cap
pairs themselves need not lie in that interval; they must avoid exactly
the full endpoint price array and the clock cells. Clock separation
comes from Pack, which requires 100 ≤ slot k on every live key. -/
structure Placement (t : Table) (u : Input F P) (x : Ctrl F P)
    (R : Nat) (w : Books P) (slot : Nat→Nat) : Prop where
  streamLow : R+296*PortBill.physical u.n≤x.index 83
  streamHigh : x.index 84≤R+312*PortBill.physical u.n
  pointerLow : R+296*PortBill.physical u.n≤x.index 85
  pointerHigh : x.index 85<R+312*PortBill.physical u.n
  avoid : ∀ k∈w.cs,slot k+2≤queueBase t u ∨ positions t u≤slot k

theorem Placement.safe (p : Placement t u x R w slot) (wide : 128≤header t)
    (h : Plan t u R x r a) (j : Nat) (hj : j=1 ∨ header t≤j ∧ j<R+281*PortBill.physical u.n) :
    publicIndex x j := by
  have := p.streamLow
  have := p.pointerLow
  have := PortRole.space h.arena wide
  exact ⟨by omega,by omega,by omega⟩

theorem Placement.unchanged (p : Placement t u x R w slot)
    (j : Nat) (l : queueBase t u≤j) (hi : j<positions t u) :
    ∀ k∈w.cs,exclude (slot k) j := by
  intro k km
  have := p.avoid k km
  unfold exclude;omega

def motion (t : Table) := adjustAll ;;ₚ PortRefresh.tick t

structure Advanced (t : Table) (u : Input F P) (x y : Ctrl F P)
    (R : Nat) (r : Roster) (w : Books P) (a : Desk F P) (mark : Nat→Option Nat)
    (δ : Lex P) (slot : Nat→Nat) : Prop where
  ready : Plan t u R y r (a.bump δ)
  prices : ∀ k∈w.cs,key y (slot k)=(w.tick a mark δ).q k
  pointer : ∀ k,w.winner a mark=some k→y.index (x.index 85)=slot k ∧ y.index (slot k+2)=k
  date : key y 10=δ
  fixed : ∀ j,publicIndex x j→j<10∨36<j→y.index j=x.index j
  untouched : ∀ j,j<8∨14≤j→j<queueBase t u ∨ positions t u≤j→
    (∀ k∈w.cs,exclude (slot k) j)→y.value j=x.value j
  field : y.field=x.field
  result : y.result=x.result

def motionBy (t : Table) (b : Bool) := adjustBy b ;;ₚ PortRefresh.tick t

theorem motionByRun (b : Bool) (h : Plan t u R x r a) (wide : 128≤header t)
    (pack : Pack x w a mark u.n R slot) (safe : BankSafe x w a u.n R slot)
    (p : Placement t u x R w slot)
    (net : Network u a mark w) (ports : Ports a mark w)
    (date : if beforeContact x w a mark then w.cap a mark=some (δ+δ)
              else contactTime x=δ+δ) :
    ∃ y,Runs sc u (motionBy t b) x y (87*w.cs.length+463*PortBill.physical u.n+112+b.toNat) ∧
      Advanced t u x y R r w a mark δ slot ∧
      (b=true→y.index 87=(if beforeContact x w a mark then 1 else 0)) := by
  obtain ⟨z,c,vals,idx,ptrWin,amt,keep,F,T,mem⟩ := adjustByRun (sc:=sc) b pack safe net ports date
  have ord := PortScanArena.order t u
  have := PortScanArena.below t u
  have lo := PortRole.space h.arena wide
  have old : Prices t u z a := by
    intro i im
    have b := h.bound i im
    have fix (j : Nat) (l : queueBase t u≤j) (k : j<positions t u) :
        z.value j=x.value j := keep j (by omega) (p.unchanged j l k)
    refine Eq.trans ?_ (h.prices _ im)
    unfold key
    rw [fix _ (by unfold ptr;omega) (by unfold ptr;omega),
      fix _ (by unfold ptr;omega) (by unfold ptr;omega)]
  have next := h.relocated (fun i m=>idx i (p.safe wide h i m)) old
  obtain ⟨y,e,g,_,new⟩ := next.tickRun sc wide amt
  have left : 128≤queueBase t u := by omega
  refine ⟨y,(c.seq e).mono (by omega),⟨next.bumped wide g new,?_,?_,?_,
    fun j pub m=>(g.fix j m).trans (idx j pub),?_,g.field.trans F,g.res.trans T⟩,fun eb=>(g.fix _ (by decide)).trans (mem eb)⟩
  · intro k km
    have high := (pack.slots k km).1
    have outside := p.avoid k km
    refine Eq.trans ?_ (vals k km)
    unfold key
    rw [g.vals _ (by omega) (by omega),g.vals _ (by omega) (by omega)]
  · intro k win
    have high := (pack.slots k (w.won win).1).1
    exact ⟨(g.fix _ (by have := pack.dest;omega)).trans (ptrWin k win).1,
      (g.fix _ (by omega)).trans (ptrWin k win).2⟩
  · refine Eq.trans ?_ amt
    unfold key
    rw [g.vals _ (by omega) (by omega),g.vals _ (by omega) (by omega)]
  · intro j small off atKey
    exact (g.vals j (by omega) (by omega)).trans (keep _ (by omega) atKey)

theorem motionRun (h : Plan t u R x r a) (wide : 128≤header t)
    (pack : Pack x w a mark u.n R slot) (safe : BankSafe x w a u.n R slot)
    (p : Placement t u x R w slot)
    (net : Network u a mark w) (ports : Ports a mark w)
    (date : if beforeContact x w a mark then w.cap a mark=some (δ+δ)
              else contactTime x=δ+δ) :
    ∃ y,Runs sc u (motion t) x y (87*w.cs.length+463*PortBill.physical u.n+112) ∧
      Advanced t u x y R r w a mark δ slot := by
  obtain ⟨y,c,q,_⟩ := motionByRun (sc:=sc) false h wide pack safe p net ports date
  exact ⟨y,c,q⟩

#print axioms Placement.safe
#print axioms Placement.unchanged
#print axioms motionByRun
#print axioms motionRun

end PortSignedCap
