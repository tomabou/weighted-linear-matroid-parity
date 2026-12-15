import WordSenderRest
import WordPriceRun
import WordCoupon
import WordOrbit
import PortChartRoundEvent
namespace WordRelative
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ForestLine.Executable BoardCalendar PortPivot BoardWalk PortChart.Exit
open PortChart.Exit.RoundState PortChart.Exit.RoundState.Rotor
open ParityDefect (single)
open RebuildMove (bud tip)
open ForestLine.Executable.Desk (Response)

set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {s z : Frontline F P} {w : Books P}
  {l : Log F P} {δ : Lex P} {xs : Legs}
  {r p t d i j k : Nat} {pool : Nat→Roster} {mark : Nat→Option Nat} {kids : List Nat}
  {routes : Nat→List Nat} {c : Cutout} {memo : Diary}
  {q : Tiles} {b : RebuildLive.State F (Lex P)} {m : k∈b.w.keys}
open Station (splitKey splitPool father dictionary remarks occupied forgetKey)
open BoardCalendar (orient itinerary)

open ParityPriceRead ParityRoute
open PortController (grand)
variable {storage : Nat→Nat→List Nat} {old : RoundState sc u s w routes storage}
  {ls : List Nat} {f g : Nat→Int} {X Y : Lex P}


open PortController SinglePortStart PortChart PortEvent ParityMachine ParityRectRun
open ParityPriceDigits (count)
open Chronicle WordOrbit

open Reopen Reopen.Gauge Reopen.Gauge.Mixed
variable {T : TensorBlocks.Table} {x y : Sheet F P} {D E : PortLedger.Record}
    {go : Rotor.Ready sc u x} {bill : Bill} {n : Nat}
    {c0 : Rotor.Cursor sc u} {inv : List (WordOrbit.Invoice F P)}
namespace Signed


open WordSize ParityPricePlain ParityGrowth
variable (a : RoundInvariant sc u s w routes storage)
variable {W : Nat}



open Heritage
open ParityConnectGate (Below)

include a
theorem leaf (m : i∈s.desk.shelf.axes) (idle : s.desk.s.g.role i=.idle)
    (own : s.mark (s.desk.s.g.block i)=some d) :
    s.desk.s.g.role d=.idle ∧ s.desk.s.g.h d=w.p d := by
  have st := a.mounted.st
  have rm := st.armed.ready.rest i m idle
  have hx := rm.2.2
  rw [own] at hx
  have ad := st.armed.quiet i m idle d (.inl hx.2)
  have net := st.escrow.marks _ _ own
  exact ⟨ad,(st.escrow.passive _ net.1 ad).trans (uncovered net.2.2)⟩

theorem route (m : i∈s.desk.shelf.axes) (idle : s.desk.s.g.role i=.idle)
    (own : s.mark (s.desk.s.g.block i)=some d) (nd : i≠d) :
    ∃ f, Tagged sc (List.range (grand u)) (s.desk.s.g.h i + w.p d) f ∧
      ∀ l,f l≠0 → l<grand u ∧ s.desk.s.owner l=s.desk.s.g.block i ∧
        f l=2*ForestLine.coeff s.desk.shelf.B l := by
  have st := a.mounted.st
  obtain ⟨rest,site,tag⟩ := st.armed.ready.rest i m idle
  rw [own] at tag
  obtain ⟨n,on,normal,cost⟩ := rest.node
  have li := (on i).mpr (site.resolve_left fun e=>nd (e.trans tag.2.symm))
  have h := cost i li
  rw [←tag.2,(leaf a m idle own).2,congrArg (ParityRoute.code (n.tag i)) a.folios.correspon.labels,
    show s.desk.s.g.h i - -w.p d = s.desk.s.g.h i + w.p d by grind] at h
  refine ⟨_,joined h h,?_⟩
  intro l e
  obtain ⟨cover,mem,sig⟩ := (normal i li).used l (by omega)
  rw [a.folios.correspon.labels] at mem
  rw [a.folios.correspon.sign] at sig
  exact ⟨List.mem_range.mp mem,cover,by omega⟩

theorem owner (rest : Rest sc u s w) (m : i∈s.desk.shelf.axes) (idle : s.desk.s.g.role i=.idle)
    (own : s.mark (s.desk.s.g.block i)=some d) :
    Tiny sc u 12 (s.desk.s.g.h i) := by
  have st := a.mounted.st
  have alive := leaf a m idle own
  obtain ⟨k,mk,eq,_⟩ := Gauge.Signed.markTop st own
  change w.stalk k=d at eq
  have fee : Tiny sc u 8 (w.q k) := rest.face _ mk
    (by rw [eq,(st.escrow.marks _ _ own).2.1];exact own) (eq.symm ▸ alive.1)
  obtain ⟨z,pos⟩ := a.folios.indexed _ mk
  have due := ((Slice.docket st a.mounted.stock.cab).both mk).2.2
  change w.p (Reopen.tip w k)+w.p (w.stalk k)=w.q k at due
  rw [eq] at due
  by_cases id : i=d
  · rw [id,alive.2,show w.p d=w.q k+ -w.p (Reopen.tip w k) by grind only]
    exact fee.add (Tiny.neg (tipTag pos.fact))
  obtain ⟨f,tag,condition⟩ := route a m idle own id
  have y := joined tag (negative pos.fact.total)
  rw [show s.desk.s.g.h i + w.p d + (s.desk.s.g.h i + w.p d) +
      - -(w.p (Reopen.tip w k) + w.p (Reopen.tip w k)) =
      s.desk.s.g.h i+w.q k+(s.desk.s.g.h i+w.q k) by grind only] at y
  have small : Tiny sc u 4 (s.desk.s.g.h i+w.q k) := by
    refine ⟨_,y,?_⟩
    intro l
    have sig := pos.fact.chart.signs l
    have one : f l=0 ∨ f l=2*ForestLine.coeff s.desk.shelf.B l :=
      by by_cases e : f l=0;exact .inl e;exact .inr (condition l e).2.2
    rcases pos.fact.chart.span l with n|n|n <;> omega
  rw [show s.desk.s.g.h i=s.desk.s.g.h i+w.q k+ -w.q k by grind only]
  exact small.add fee.neg

theorem idleSmall (rest : Rest sc u s w) (m : i∈s.desk.shelf.axes)
    (idle : s.desk.s.g.role i=.idle) : Tiny sc u 12 (s.desk.s.g.h i) := by
  have st := a.mounted.st
  cases own : s.mark (s.desk.s.g.block i) with
  | some d => exact owner a rest m idle own
  | none =>
    have bare := fun k mk => st.ports.unmarked st.escrow.toNetwork own (l:=k) mk
    have real : i∈ends (PortChart.Exit.graph u) := by
      obtain ⟨g,mg,scope⟩ := st.plain.tiny i m own
      rcases (scope _ m).mp rfl with e|e
      · rw [e];exact (bothEnds mg).1
      rw [e];exact (bothEnds mg).2
    rw [st.escrow.passive _ m idle,uncovered bare]
    exact (rest.real _ real own idle).mono (by decide)
#print axioms idleSmall
#print axioms route
end Signed
end WordRelative
