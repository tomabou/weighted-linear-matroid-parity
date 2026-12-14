import PortPriceDigit
import BoardFalling
import BoardReserve
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! A due bud has height equal to minus its tip price. Its local
wheel consequently encodes twice the *actual* globally indexed
sender height. The real coordinates supporting this wheel belong to
its block, and to no other currently due block. -/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityBare ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
open ForestLine (Touch)
open Sweeper (Weather Witness Clear Pass Repair)
set_option maxHeartbeats 1600000
set_option maxRecDepth 6800
variable {F P : Type} {u : Input F P} {a : Desk F P} {s z : Frontline F P}
  {mark : Nat → Option Nat} {w : Books P} {i j x y k : Nat} {d : Diary}
  {L H : List Nat} {r t b : Nat} {c : Cutout} {xs : Nat→List Nat}
open ParityBR ParityBRUnique ParitySenderCuts
open SinglePortStart PortController ParityDefect
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] {sc : Scalars P}
  [LT P] [Std.LawfulOrderLT P] {δ : Lex P}

variable {routes : Nat→List Nat} {storage : Nat→Nat→List Nat}
set_option linter.unusedSectionVars false


namespace DueNow
open Reopen.Gauge
open ParityPriceRead (Enc)
open ParityShieldPort (depth)
variable (d₀ : DueNow s w k) (h : Station sc u s w)
include d₀ h

theorem marked :
    s.mark (s.desk.s.g.block (w.stalk k))=some (w.stalk k) ∧
    s.desk.s.g.role (w.stalk k)=.plus :=
  h.flag d₀.1 d₀.2.1

theorem nonroot : s.desk.s.prev (s.desk.s.g.block (w.stalk k))≠none := by
  intro off
  obtain ⟨tag,si⟩ := d₀.marked h
  have blank := h.plain.root _ si off
  exact Option.some_ne_none _ (tag.symm.trans blank)

theorem covers (mi : i∈s.desk.shelf.axes) :
    w.sets k i=true ↔ s.desk.s.g.block i=s.desk.s.g.block (w.stalk k) ∧ i≠w.stalk k :=
  h.tagAll d₀.1 d₀.2.1 mi

theorem separate (d₁ : DueNow s w j) (ne : k≠j) :
    s.desk.s.g.block (w.stalk k)≠s.desk.s.g.block (w.stalk j) := by
  intro eq
  have bud := Option.some.inj (((d₀.marked h).1.symm.trans (congrArg s.mark eq)).trans
    (d₁.marked h).1)
  have both (i : Nat) (mi : i∈s.desk.shelf.axes) : w.sets k i=w.sets j i := by
    apply Bool.eq_iff_iff.mpr
    rw [d₀.covers h mi,d₁.covers h mi,bud]
  obtain ⟨l,r⟩ := h.escrow.axes d₀.1
  have own := (h.escrow.own _ d₀.1 _ d₀.1).mpr rfl
  rw [both _ l,both _ r] at own
  exact ne ((h.escrow.own _ d₁.1 _ d₀.1).mp own).symm

theorem realHome (m : Ground u w k i) :
    s.desk.s.g.block (2*i)=s.desk.s.g.block (w.stalk k) :=
  ((d₀.covers h (h.escrow.loc.scope k d₀.1 _ m.2)).mp m.2).1

theorem tagPrice : s.desk.s.g.h (w.stalk k) = w.p (w.stalk k) := by
  obtain ⟨tag,si⟩ := d₀.marked h
  have clear := (h.escrow.marks _ _ tag).2.2
  have zero : depth w.sets w.q w.cs (w.stalk k)=0 := by
    generalize w.cs=L at clear ⊢
    induction L with
    | nil => rfl
    | cons l cs ih =>
      rw [depth,clear _ List.mem_cons_self,ih (fun _ he=>clear _ (List.mem_cons_of_mem _ he))]
      simp only [Bool.false_eq_true,↓reduceIte]
      grind only
  rw [h.escrow.ledger.prices _ (h.armed.ready.live.book.candidate si),ParityProgressWitness.height,zero]
  grind only

theorem twice {Z : Disc} (v : Positioned sc u s.desk.shelf w k Z) :
    Enc sc (s.desk.s.g.h (w.stalk k)+s.desk.s.g.h (w.stalk k))
      (ParityRoute.code Z.wheel.total (List.range (grand u))) := by
  have due := h.escrow.due k d₀.1
  have zero := d₀.2.2
  have cost : w.p (w.stalk k)+w.p (Reopen.tip w k)=0 := by
    unfold Books.stalk Reopen.tip
    split <;> grind only
  rw [d₀.tagPrice h,show w.p (w.stalk k)+w.p (w.stalk k)=
    -(w.p (Reopen.tip w k)+w.p (Reopen.tip w k)) by grind only]
  exact v.fact.total

#print axioms marked
#print axioms nonroot
#print axioms separate
#print axioms realHome
#print axioms tagPrice
#print axioms twice
end DueNow
end PortChart.Exit
