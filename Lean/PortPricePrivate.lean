import PortPriceBud
import BoardGaugeSigns
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Two falling minima cannot hit zero together on a positioned
chart. Choose a deeper one, not a special orientation of the fork.
At its private normal coordinate the other sender has no digit.
The doubled local wheel uses this coordinate once, whereas a doubled
global sender difference uses it either zero or twice. -/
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
variable (d₀ : DueNow s w k) (h : Station sc u s w)
include d₀ h

def sender (d₀ : DueNow s w k) (h : Station sc u s w) : s.desk.s.Sender :=
  ⟨w.stalk k,(d₀.marked h).2⟩

local notation "A" => s.desk.s
local notation "f" => h.armed.ready.live.book
local notation "T" => h.armed.ready.live.book.tree

theorem priceCode (labels : Station.Typeface u s.desk) :
    Enc sc ((A).g.h (w.stalk k)-⟨0,(A).origin.aux⟩)
      (ParityRoute.code ((T).digit (d₀.sender h)) (List.range (grand u))) := by
  rw [←labels.list]
  exact (T).encode (f).equation (d₀.sender h)

theorem normalizedDigit (labels : Station.Typeface u s.desk)
    (home : Ground u w k i) (mem : i∈List.range (grand u)) :
    (T).digit (d₀.sender h) i=0 ∨
      (T).digit (d₀.sender h) i=ForestLine.coeff s.desk.shelf.B i := by
  have on : (T).owns ((T).unit (d₀.sender h)) i := (labels.owner _ mem).trans (d₀.realHome h home)
  rw [(T).here _ _ on]
  have atKey : (A).At ((A).g.block (w.stalk k)) (w.stalk k) := ⟨(d₀.marked h).2,rfl⟩
  obtain ⟨n,key,_,normal,slot⟩ := (f).sameSlot atKey
  change (f).part (d₀.sender h) i=0 ∨
    (f).part (d₀.sender h) i=ForestLine.coeff s.desk.shelf.B i
  rw [slot (d₀.sender h) rfl]
  by_cases nz : n.tag (w.stalk k) i=0
  · exact .inl nz
  right
  exact ((normal (d₀.nonroot h) _ ((key _).mpr atKey)).used _ nz).2.2.trans
    (congrFun labels.sign i)

theorem shallowImpossible (labels : Station.Typeface u s.desk) (d₁ : DueNow s w j)
    {Z Y : Disc} (left : Positioned sc u s.desk.shelf w k Z)
    (right : Positioned sc u s.desk.shelf w j Y)
    (ne : k≠j)
    (le : (A).level ((A).g.block (w.stalk j))≤(A).level ((A).g.block (w.stalk k))) :
    False := by
  obtain ⟨r,b,st⟩ := left.fact.chart.origin
  obtain ⟨l,slot,digit,_⟩ := left.fact.chart.rule.odd r st.key
  have mem := left.fact.chart.rule.scope _ slot.1
  have apart := d₀.separate h d₁ ne
  have silent : ¬Ground u w j l := fun m=>
    apart ((d₀.realHome h slot.1).symm.trans (d₁.realHome h m))
  have own : (T).owns ((A).g.block (w.stalk k)) l :=
    (labels.owner _ mem).trans (d₀.realHome h slot.1)
  have zero : (T).digit (d₁.sender h) l=0 := (T).off (d₁.sender h) _ apart.symm le _ own
  exact Deadlines.noCommonDigit left.fact.chart.span right.fact.chart.span
    ((T).bounded _) ((T).bounded _) (d₀.twice h left) (d₁.twice h right)
    (d₀.priceCode h labels) (d₁.priceCode h labels) mem digit (right.fact.chart.rule.silent _ silent)
    (d₀.normalizedDigit h labels slot.1 mem) zero

theorem unique (labels : Station.Typeface u s.desk)
    (placed : PositionedAll sc u s.desk.shelf w) (d₁ : DueNow s w j) : k=j := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨_,left⟩ := placed _ d₀.1
  obtain ⟨_,right⟩ := placed _ d₁.1
  rcases Nat.le_total ((A).level ((A).g.block (w.stalk j)))
      ((A).level ((A).g.block (w.stalk k))) with le|le
  · exact d₀.shallowImpossible h labels d₁ left right ne le
  exact d₁.shallowImpossible h labels d₀ right left (Ne.symm ne) le

#print axioms priceCode
#print axioms normalizedDigit
#print axioms shallowImpossible
#print axioms unique
end DueNow
end PortChart.Exit
