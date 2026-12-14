import PortRefreshMotion
import PortShadowCircuit

/-! An explicit footprint for the current cut charges, strictly stronger
than the placement information for the descriptor array itself. -/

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

def Outside (n R : Nat) (w : Books P) (slot : Nat→Nat) : Prop :=
  ∀ k∈w.cs,slot k+2≤base n R ∨ base n R+2*physical n≤slot k

theorem Outside.ofHigh (high : ∀ k∈w.cs,R+296*physical n≤slot k) :
    Outside n R w slot := by
  intro k km
  exact Or.inr (by have := high k km;unfold base;omega)

/-- Seven-word cards in any region above the start of the capacity
workspace give disjoint charge pairs. This is only a footprint fact:
the stream/pointer protection remains a separate layout obligation. -/
theorem Outside.cards {B : Nat} {offset : Nat→Nat}
    (above : R+296*physical n≤B) (packed : ∀ k∈w.cs,slot k=B+7*offset k) :
    Outside n R w slot :=
  .ofHigh (fun k km=>by rw [packed k km];omega)

theorem keptSigned (g : Advanced t u x y R r w a mark δ slot)
    (h : Plan t u R x r a) (wide : 128≤header t) (p : Outside u.n R w slot)
    (old : Signed u.n R x a w) : Signed u.n R y (a.bump δ) w := by
  have lo := PortRole.space h.arena wide
  have := PortScanArena.order t u
  have := PortScanArena.below t u
  apply SignedAt.transport (a:=a) old h.bound
  intro i l b
  refine g.untouched i (by omega) (by omega) ?_
  intro k km
  have := p k km
  unfold base at this
  unfold exclude;omega

theorem keptTags (g : Advanced t u x y R r w a mark δ slot)
    (h : Plan t u R x r a) (wide : 128≤header t) (p : Placement t u x R w slot)
    (old : Tagged (PortScanArena.mark u.n R) (physical u.n) x mark) :
    Tagged (PortScanArena.mark u.n R) (physical u.n) y mark := by
  intro i l
  have := PortRole.space h.arena wide
  have := PortScanArena.order t u
  have := PortScanArena.below t u
  refine Eq.trans (g.fixed _ (p.safe wide h _ ?_) ?_) (old i l) <;>
    unfold PortArm.Donor.bank PortScanArena.mark <;>omega

#print axioms Outside.ofHigh
#print axioms Outside.cards
#print axioms keptSigned
#print axioms keptTags

end PortShadow
