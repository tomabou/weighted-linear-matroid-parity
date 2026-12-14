import PortShadowSlots

/-! Both signed vectors move in one literal program. Cut charges and
the release flag remain intact through the dense all-coordinate step. -/

namespace PortShadow
open Lean.Grind ParityPrice ParityCode ParityMachine
open PortChart hiding key choose physical
open PortDeadlineMerge (key cell)
open PortChart.PriceBank (regs)
set_option maxHeartbeats 5200000
set_option maxRecDepth 6600
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] {sc : Scalars P} {u : Input F P}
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
open PortBill (physical)
open PortSignedCap (Placement publicIndex Advanced Pack BankSafe motionBy beforeContact
    contactTime motionByRun exclude)
open PortArm.Donor (Tagged)

structure Moved (t : Table) (u : Input F P) (x y : Ctrl F P)
    (R : Nat) (r : Roster) (w : Books P) (a : Desk F P) (mark : Nat→Option Nat)
    (δ : Lex P) (slot : Nat→Nat) : Prop where
  ready : Plan t u R y r (a.bump δ)
  signed : Signed u.n R y (a.bump δ) (w.tick a mark δ)
  prices : ∀ k∈w.cs,key y (slot k)=(w.tick a mark δ).q k
  pointer : ∀ k,w.winner a mark=some k→y.index (x.index 85)=slot k ∧ y.index (slot k+2)=k
  date : key y 10=δ
  fixed : ∀ j,publicIndex x j→j<10∨36<j→y.index j=x.index j
  untouched : ∀ j,j<8∨14≤j→j<queueBase t u ∨ positions t u≤j→
    (∀ k∈w.cs,exclude (slot k) j)→
    j<base u.n R ∨ base u.n R+2*physical u.n≤j→y.value j=x.value j
  field : y.field=x.field
  result : y.result=x.result

def advance (t : Table) := motionBy t true ;;ₚ update t

theorem advanceRun (h : Plan t u R x r a) (wide : 128≤header t)
    (pack : Pack x w a mark u.n R slot) (safe : BankSafe x w a u.n R slot)
    (p : Placement t u x R w slot) (outside : Outside u.n R w slot)
    (net : Network u a mark w) (ports : Ports a mark w)
    (date : if beforeContact x w a mark then w.cap a mark=some (δ+δ)
              else contactTime x=δ+δ)
    (tags : Tagged (PortScanArena.mark u.n R) (physical u.n) x mark)
    (old : Signed u.n R x a w) :
    ∃ y,Runs sc u (advance t) x y (87*w.cs.length+978*physical u.n+218) ∧
      Moved t u x y R r w a mark δ slot ∧
      y.index 87=(if beforeContact x w a mark then 1 else 0) := by
  obtain ⟨z,c,g,m⟩ := motionByRun (sc:=sc) true h wide pack safe p net ports date
  obtain ⟨y,j,e,next,day,sg⟩ := updateRun sc g.ready wide (keptTags g h wide p tags)
    (keptSigned g h wide outside old) g.date
  refine ⟨y,(c.seq j).mono (by unfold fee;simp;omega),⟨next,sg,?_,?_,day,
      fun i pub hi=>(e.ix _ hi).trans (g.fixed i pub hi),?_,e.field.trans g.field,
      e.res.trans g.result⟩,(e.ix _ (by decide)).trans (m rfl)⟩
  · intro k km
    have high := (pack.slots k km).1
    have := outside _ km
    refine Eq.trans ?_ (g.prices k km)
    unfold key
    rw [e.val _ (by omega) (by omega),e.val _ (by omega) (by omega)]
  · intro k win
    have high := (pack.slots k (w.won win).1).1
    exact ⟨(e.ix _ (by have := pack.dest;omega)).trans (g.pointer k win).1,
      (e.ix _ (by omega)).trans (g.pointer k win).2⟩
  · intro j small off atKey out
    exact (e.val j (by omega) out).trans (g.untouched _ small off atKey)

#print axioms advanceRun

end PortShadow
