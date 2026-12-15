import PortPricePrivate
import PortChartSignedFolios
import BoardReleaseGuard
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! All falling minimizers are tracked before the shift. Once the
actual signer placements are used there is at most one, and deleting
the chosen cut leaves every old cut strictly positive. -/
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


open Reopen.Gauge.Mixed (Folios)
namespace Station
variable (h : Station sc u s w) (even : u.m%2=0) (cab : Cabinet s w)
  (closed : Closed s.desk.s.g s.desk.shelf.M)
  (timed : s.desk.timed (w.cap s.desk s.mark) sc=some δ) (pos : 0<δ)
  (prior : Folios sc u s w routes)
include h even cab closed timed pos prior

theorem onlyMature (m : Mature s w δ k) (n : Mature s w δ j) : k=j := by
  have next := h.advance closed timed pos
  have index := prior.clock h even cab δ
  have font : Typeface u (s.shift δ).desk :=
    ⟨index.correspon.labels,index.correspon.sign,index.correspon.owner⟩
  have old (i : Nat) (d : Mature s w δ i) :
      DueNow (s.shift δ) (w.tick s.desk s.mark δ) i :=
    ⟨d.1,d.2.1,Books.zeroAt h.escrow.toNetwork d.1 d.2.1 d.2.2⟩
  exact (old _ m).unique next font index.indexed (old _ n)

theorem survived (stock : Listed s w) (m : Mature s w δ k) :
    (forgetKey (w.tick s.desk s.mark δ) k).paidAll := by
  have bound := Books.capExact ((Desk.exactly h.armed.ready.live.sparse).mp timed)
  intro j mj
  obtain ⟨ne,mem⟩ := h.escrow.unique.mem_erase_iff.mp (show j∈w.cs.erase k from mj)
  exact (stock.classify h mem pos bound).resolve_right (fun n=>
    ne (h.onlyMature even cab closed timed pos prior n m))

theorem residualPrice (stock : Listed s w) (eq : w.cap s.desk s.mark=some (δ+δ)) :
    ∃k,w.winner s.desk s.mark=some k ∧ Mature s w δ k ∧
      (forgetKey (w.tick s.desk s.mark δ) k).paidAll ∧
      ∀j,(w.tick s.desk s.mark δ).q j=0 → j∈w.cs → j=k := by
  obtain ⟨k,win,m,drop,total⟩ := Books.capRead eq
  have yes : Mature s w δ k := ⟨m,drop,total⟩
  exact ⟨k,win,yes,h.survived even cab closed timed pos prior stock yes,
    fun _ z mj=>h.onlyMature even cab closed timed pos prior ((stock.zero h mj pos).mp z) yes⟩

#print axioms onlyMature
#print axioms survived
#print axioms residualPrice
end Station
end PortChart.Exit
