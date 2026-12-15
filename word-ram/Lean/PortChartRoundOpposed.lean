import PortChartRoundCharge
import BoardChroniclePeer
/-! Gate and bud on opposite sides of a direct child cannot tie when
there is a sibling: one of that sibling's private coordinates has odd
total, and the two traces are complementary on that coordinate. -/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable
open ParityDefect (defect)
open ParityBridge (Basis)
open PortPivot (normalized)
open Reopen Reopen.Gauge Reopen.Gauge.Heritage Reopen.Gauge.Mixed
open PortController (span)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
set_option maxRecDepth 7000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w : Books P}
  {xs routes : Nat→List Nat} {h : Harvest F P} {i j : Nat} {storage : Nat→Nat→List Nat}
variable {z : Frontline F P} {b : Books P} {k t d : Nat} {δ : Lex P}
open ParityGuard (Closed)
open ParityGuard ParityBud ParitySenderTrack BoardCalendar
open Station (forgetKey)
variable {l : Log F P} {q : Pocket F P} {r : Nat} {c : Cutout}

open PortController (grand)
open PortChart.Street
variable {f : FiveRoundsLedger.Family} {label : Nat→Nat}

theorem opposed (g : Wheel) (A : Nat→Prop) (σ : Nat→Int) (ls : List Nat)
    (ch : g.Chart ls σ A)
    {y x : Lex P} (eq : x=y)
    {left right : Nat→Int} (lft : g.Trace ls σ A i true left)
    (rgt : g.Trace ls σ A i false right)
    (e : ParityPriceRead.Enc sc x (ParityRoute.code left ls))
    (e' : ParityPriceRead.Enc sc y (ParityRoute.code right ls))
    (peer : ∃j,g.use j ∧ i≠j) : False := by
  obtain ⟨j,m,ne⟩:=peer
  obtain ⟨v,own,odd,nz⟩:=ch.rule.odd j m
  have off : g.own v≠i := by rw [own.2];exact ne.symm
  have same:=ch.read (lft.span ch) (rgt.span ch) lft.silent rgt.silent e e'
    (congrArg ParityPrice.Lex.aux eq)
  have equal : g.side i true v=g.side i false v := by
    rw [←lft.external v off,←rgt.external v off,same]
  have sum : g.side i true v+g.side i false v=g.total v :=
    ch.rule.sum i lft.member true v off
  by_cases zero : g.side i true v=0
  · omega
  have full:=(ch.rule.digits i lft.member true v zero).2.2
  omega

theorem Station.noPeerTie (base : Station sc u s w) (top : Topology w)
    (prior : Folios sc u s w routes) (even : u.m%2=0)
    (place : Chronicle.Placement u w f label)
    (forest : PortLedger.Forest (grand u) f)
    (mk : k∈w.cs) (child : Child w j k)
    (on : i∈routes j) (eq : H w i=H w (w.stalk j)) : False := by
  obtain ⟨disc,position⟩:=prior.indexed k mk
  have v:=position.fact
  have book : Docket w:=⟨top,base.escrow.unique,base.escrow.own,base.escrow.due⟩
  have face:=v.marked j child
  obtain ⟨a,t,fee⟩:=v.markedAt book mk even child (prior.stored _ child.key).1 on
  obtain ⟨b,p,cost⟩:=v.back book mk face.1 face.2.2 (book.childDepth mk child)
  apply opposed _ _ _ _ v.chart (congrArg (fun x=>x-Gauge.start w k) eq) t p fee cost
  rcases place.peer forest mk child with ⟨i,un⟩|⟨l,other,ne⟩
  · exact ⟨_,(v.plain _ un).1,by omega⟩
  exact ⟨_,(v.marked _ other).1,by omega⟩

#print axioms opposed
#print axioms Station.noPeerTie
end PortChart.Exit
