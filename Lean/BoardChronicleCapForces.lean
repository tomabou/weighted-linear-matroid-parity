import BoardChronicleMetered

namespace PortChart.Exit.Chronicle
open Lean.Grind ParityCode ParityPrice ParityBud ParityConnectGate ParityPeelPass
  ForestLine.Executable
open Reopen Reopen.Gauge Reopen.Gauge.Heritage
open PortController (grand)
open FiveRoundsLedger (Family below nodes kids)
open PortLedger (Forest Valid Record cuts FamilyDrop)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
variable {F P : Type} [IntModule P] [LE P] {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w v : Books P}
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {h : Harvest F P}
  {k l i j x y a b g : Nat} {L : List Nat} {f : Family} {d : Record} {label : Nat→Nat}
variable [Field F] [DecidableEq F] [DecidableLE P] [DecidableEq P]
  [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {D r t : Nat} {c : Cutout}
open PortPivot ParityLayout ParitySenderTrack
open ForestLine.Executable (Cutout)
local notation "At" => s.desk.s.g.block
local notation "Gate" => s.desk.s.gate
local notation "Span" => c.keys s.desk.s.g.block
local notation "New" => w.folder s.desk c t b
local notation "K" => Desk.spare w.cs
open PortLedger (Outside Valid Record UniqueIn)
open PortPulse (Calls pause active make)
open FiveScanOuter (Chain)
variable {o : PortLedger.Outside} {prior : Calls} {δ : Lex P} {new : Record}
open Station (forgetKey)
open BoardCalendar (Log)
variable {z : Frontline F P} {l₀:Log F P} {q:Pocket F P} {a₀:RoundState sc u s w routes storage}
open BoardCalendar (Sample Adjust)
open FiveStoreBudget (adds forced)
open PortOuterCalendar (tasks)
open PortPrefix (Extends size)
open PortBill (lines physical)
open PortBufferStart (blank)
open PortEpoch (Account)
variable {V W Z : PortPrefix.Book F P} {pts : List (Sample F P)} {clock : Sample F P}
  {rank rem : Nat} {d' : Record}

open BoardCalendar BoardWalk

/-- Although the reheader and the price accounting unpack a split
independently, the number of active labels at the recut is forced
by the actual output masks, not by the chosen decomposition. -/
theorem Birth.span_le {other:Frontline F P} {e:Cutout} {a':Nat}
    (p:Placement u w f label) (m:Birth sc u s w c t b r)
    (n:Birth sc u other w e t b a')
    (same : w.folder s.desk c t b=w.folder other.desk e t b) :
    (c.keys s.desk.s.g.block).length ≤ (e.keys other.desk.s.g.block).length := by
  have nd:=nd_map m.unique (m.separate p)
  have sub : (c.keys s.desk.s.g.block).map (token s w label) ⊆
      (e.keys other.desk.s.g.block).map (token other w label) := by
    intro i hi
    rw [m.exactSlots,same] at hi
    exact n.exactSlots.mpr hi
  have bound:=PortLedger.placed ⟨nd,sub⟩
  simpa only [List.length_map] using bound

theorem Finished.honors (bill:Finished sc u q w t b d d')
    (hot:q.result.spent=true) (pl:Placement u w f label)
    (born:Birth sc u s w c t b r)
    (book:q.result.book=w.folder s.desk c t b) :
    reward d+1+2*(c.keys s.desk.s.g.block).length+2≤reward d' := by
  unfold Finished at bill
  rw [ite_eq_left hot] at bill
  obtain ⟨pre,prev,leaf,legs,app,tree,stem,fresh,after,pay⟩:=bill
  have other:=Birth.hot app app.stock.cab born.even tree stem fresh
  have rank:=Birth.span_le pl born other (book.symm.trans after)
  omega

#print axioms Birth.span_le
#print axioms Finished.honors
end PortChart.Exit.Chronicle
