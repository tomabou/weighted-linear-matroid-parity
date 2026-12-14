import PortRefreshMove
import PortRefreshRaw

/-! Re-enter the width-N clock directly from signed-cap selection.
The paired value in 10/11 is copied to the old ABI 12/13; even the
original cap, amount, owner roles and recorded endpoint labels survive. -/
namespace PortRefresh
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open PortChart.Exit.Sweeper (Cue Plays stage deck card order lane Within)
open PortChart.Exit.Sweeper.Driver (words tag program price)
open TensorBlocks (Table)
open StencilPort (header)
open ForestLine.Executable (Desk Frontline)
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z w v : Ctrl F P} {u : Input F P} {t : Table}
  {a b e : Cue} {cs ds es ls rs ps qs : List Cue} {D : Nat→Nat}
  {N T M B A n R i j k l p q : Nat} {f : Frontline F P}
open PortArm (owner slot pointer Directory)
open PortArm.Donor (Tagged)
open PortRoster (Roster Encoded Shows Slot)
open PortRoster.Stem (encode)
open PortChart.Exit (Station Books)
open PortScanArena (mark Arena)
open PortChart.Exit.Sweeper (scheduling stageEq deckSize axisCol)
open PortChart.Replay (hop jumped hopRun Untouched)
variable {r : Roster} {h₀ : Books P} {L : Nat}
open PortScrub (atRun atStep)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}
open PortDeadlineMerge (key)
open PortLaunch.Records (ptr)
variable {m d : Nat} {ys : List Nat}
open ParityPrice (Lex)
variable {a₀ : Desk F P}

def clockLocals : List Atom := [.lit 12 10,.lit 13 12,.mov 23 10,.mov 35 1]
def preTick (t : Table) :=
  ((((PortRole.recover t ;;ₚ PortRoster.prep t) ;;ₚ atStep 36 36 280) ;;ₚ
    block clockLocals) ;;ₚ twin false)

structure Loaded (t : Table) (u : Input F P) (R : Nat) (x y : Ctrl F P) : Prop where
  fix : ∀ i,i<10∨36<i→y.index i=x.index i
  field : y.field=x.field
  res : y.result=x.result
  vals : ∀ i,i<12∨14≤i→y.value i=x.value i
  left : y.index 23=queueBase t u
  roles : y.index 36=PortRole.bank u.n R
  size : y.index 35=physical u.n
  amount : key y 12=key x 10

theorem preTickRun (sc : Scalars P) (sp : PortFreshBank.Space t u x)
    (ar : Arena t u R x) (size : x.index 1=physical u.n) :
    ∃ y,Runs sc u (preTick t) x y (448*physical u.n+77) ∧ Loaded t u R x y := by
  obtain ⟨v,c,h,ptr,_,root⟩ := beginAt sc sp ar
  have dim := (h.same 1 (by decide)).trans size
  obtain ⟨w,k,m⟩ := atRun sc u v 36 36 280 (by decide) (by decide)
  let z := after sc w clockLocals
  have a : z.index 12=10 := rfl
  have b : z.index 13=12 := rfl
  obtain ⟨y,e,f⟩ := twinRun sc u false a b (by omega)
  have val : z.value=x.value := m.val.trans h.val
  have p := (m.fix 10 (by decide) (by decide)).trans ptr
  have q := (m.fix 1 (by decide) (by decide)).trans dim
  have r : w.index 36=PortRole.bank u.n R := by
    rw [m.sum,dim,root];unfold PortRole.bank;omega
  refine ⟨y,(((c.seq k).seq (straight sc u w clockLocals)).seq e).mono (by change _+4+8≤_;omega),
    ?_,f.field.trans (m.field.trans h.field),f.res.trans (m.res.trans h.res),
    fun i hi=>(f.vals _ hi).trans (congrFun val i),
    (f.keep _ (by decide) (by decide)).trans p,
    (f.keep _ (by decide) (by decide)).trans r,
    (f.keep _ (by decide) (by decide)).trans q,?_⟩
  · intro i hi
    rw [f.keep _ (by omega) (by omega)]
    simp [z,clockLocals,after,act,setI,put,show i≠12 by omega,show i≠13 by omega,
      show i≠23 by omega,show i≠35 by omega,m.fix i (by omega) (by omega),h.same i hi]
  change key y 12=_
  have paid : key y 12=key z 10 := f.copy
  rw [paid];unfold key;rw [val]

#print axioms preTickRun

end PortRefresh
