import BoardPositionRelay
/-! A release augments the executable receipt with the updated finite
route-word map. Dropping the numerically greatest key may cause the
same address to be used immediately. The surviving keys do not include
that address. -/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ForestLine.Executable BoardCalendar PortPivot BoardWalk ParitySenderTrack ParityGrowthFork ParityUnits
open Reopen.Gauge (Corresponds PositionFrame Docket)
open Reopen.Gauge.Mixed (Folios)
open Reopen.Gauge.Stack (extend)
open ForestLine.Executable.Desk (Response)
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {s : Frontline F P} {w : Books P}
  {l z : Log F P} {δ : Lex P} {xs : Legs}
  {r p t d i j k : Nat} {pool : Nat→Roster} {mark : Nat→Option Nat} {kids : List Nat}
  {routes : Nat→List Nat} {c : Cutout}

structure Pocket (F P : Type) where
  result : Settlement F P
  pages : Nat→List Nat

namespace Pocket
def put (z : Log F P) (mark : Nat→Option Nat) (pool : Nat→Roster)
    (w : Books P) (kids : List Nat) (xs : Legs) (r p t d : Nat) (routes : Nat→List Nat) :
    Pocket F P :=
  let out := Settlement.done z mark pool w kids xs r p t d
  ⟨out,if out.spent then extend z.desk w (conduit r xs) routes else routes⟩

structure Entries (a : Pocket F P) (w : Books P) (routes : Nat→List Nat) : Prop where
  labels : a.result.book.cs=if a.result.spent then Desk.spare w.cs::w.cs else w.cs
  fresh : a.result.spent=true → a.result.book.q (Desk.spare w.cs)=0
  preserve : ∀j∈w.cs,a.result.book.link j=w.link j ∧ a.result.book.sets j=w.sets j ∧
    a.result.book.q j=w.q j ∧ a.pages j=routes j

structure Indexed (a : Pocket F P) (sc : Scalars P) (u : Input F P)
    (w : Books P) (routes : Nat→List Nat) : Prop extends a.Entries w routes where
  both : Double a.result.front.desk.shelf a.result.book
  folios : Folios sc u a.result.front a.result.book a.pages

local notation "C" => (conduit r xs)
local notation "V" => (put z mark pool w kids xs r p t d routes)

theorem entries : (V).Entries w routes := by
  have stem : z.desk.s.before (C)=some r := Log.closedStem
  unfold put Settlement.done
  split
  · let a := z.desk
    change Entries ⟨⟨_,_,_,w.folder a (C) t d,_,true⟩,extend a w (C) routes⟩ w routes
    rw [Books.folder,show a.s.before (C)=some r from stem]
    refine ⟨rfl,fun _=>?_,?_⟩
    · exact ite_eq_left rfl
    intro j m
    have free : Desk.spare w.cs∉w.cs := fun h=>Nat.lt_irrefl _ (Desk.spareGt h)
    obtain ⟨link,sets,price⟩ := Books.atOld (U:=area a (C) t) (z:=joint a t d r)
      (p:=install w.p a.s.g.h (a.tag (C) t d)) free m
    exact ⟨link,sets,price,Reopen.Gauge.Stack.retained m⟩
  exact ⟨rfl,fun h=>Bool.false_ne_true h |>.elim,fun _ _=>⟨rfl,rfl,rfl,rfl⟩⟩

theorem Indexed.before {a : Pocket F P} (h : Indexed a sc u w routes) :
    Station.Typeface u a.result.front.desk ∧
    Station.Backed sc u a.result.front a.result.book a.pages :=
  ⟨⟨h.folios.correspon.labels,h.folios.correspon.sign,h.folios.correspon.owner⟩,
    fun j mj _ _ _=>h.folios.stored j mj⟩

#print axioms entries
end Pocket
end PortChart.Exit
