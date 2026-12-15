import RebuildRep
import PortChartContactRoots
import BoardPositionPay

/-!
# Source encoding persists through a paid retirement

No positive-forest hypothesis: the hidden clock reset can lower prices,
so we re-read the source values from the actual refreshed ledger.
-/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ForestLine.Executable BoardCalendar PortPivot BoardWalk
open ParityDefect (single)
open RebuildMove (bud tip)
open ForestLine.Executable.Desk (Response)

set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {s : Frontline F P} {w : Books P}
  {l z : Log F P} {δ : Lex P} {xs : Legs}
  {r p t d i j k : Nat} {pool : Nat→Roster} {mark : Nat→Option Nat} {kids : List Nat}
  {routes : Nat→List Nat} {c : Cutout} {a : Diary}
  {q : Tiles} {b : RebuildLive.State F (Lex P)} {m : k∈b.w.keys}

theorem Roots.freshen (v : Roots sc u s) (base : Harvest.Present sc u s w) :
    Roots sc u base.base.freshen := by
  intro e me one
  obtain ⟨off,price⟩:=v e me one
  refine ⟨off,?_⟩
  intro i mi
  have eq := (base.base.exposure (l:=init s.desk) rfl).sender
    base.base.armed.ready.live.book (base.speaking me one i mi)
  change BoardHeight.h base.base.board i=s.desk.s.g.h i at eq
  change ParityPriceRead.Enc sc (BoardHeight.h base.base.board i-s.desk.s.origin) _
  rw [eq]
  exact price i mi

theorem cascadeOrigin : (Log.cascade q pool l r xs).desk.s.origin=l.desk.s.origin := by
  induction xs generalizing l r with
  | nil=>rfl
  | cons head rest ih=>
    obtain ⟨x,y⟩:=head
    exact ih (l:=l.wake (pool (q.key x)) r x) (r:=y)

theorem openStamp :
    let a:=l.openNow b k m q pool r p xs
    a.desk.shelf.B=l.desk.shelf.B ∧ a.desk.s.g.h=l.desk.s.g.h ∧
      a.desk.s.origin=l.desk.s.origin := by
  unfold Log.openNow
  dsimp only
  rw [Log.chart.1,Log.chart.2.2.1,cascadeOrigin]
  exact ⟨rfl,rfl,rfl⟩

variable {others : Nat→Roster}
theorem Roots.postArm (v : Roots sc u s)
    (same : l.desk=s.desk) :
    let y:=l.openNow b k m q pool r p xs
    let a:Frontline F P:=⟨(y.shade others).desk,mark,others⟩
    a.desk.shelf.B=s.desk.shelf.B ∧ Roots sc u a := by
  obtain ⟨basis,height,origin⟩ := openStamp (l:=l) (b:=b) (m:=m) (q:=q)
    (pool:=pool) (r:=r) (p:=p) (xs:=xs)
  rw [same] at basis height origin
  let y:=l.openNow b k m q pool r p xs
  exact ⟨basis,v.priceSame basis (by
    intro i _
    change y.desk.s.g.h i-y.desk.s.origin=_
    rw [show y.desk.s.g.h=_ from height,show y.desk.s.origin=_ from origin])⟩

theorem Roots.put (v : Roots sc u (Frontline.mk z.desk mark pool))
    (basis : z.desk.shelf.B=s.desk.shelf.B)
    (axes : ends (graph u)⊆l.desk.shelf.axes)
    (names : (Pocket.put z mark pool w kids xs r p t d routes).result.spent=true →
      l.FreePair t d) :
    let a := (Pocket.put z mark pool w kids xs r p t d routes).result.front
    a.desk.shelf.B=s.desk.shelf.B ∧ Roots sc u a := by
  change (Settlement.done z mark pool w kids xs r p t d).spent=true→_ at names
  rw [Settlement.spentDone] at names
  unfold Pocket.put Settlement.done
  split
  next yes =>
    obtain ⟨noT,noD,_⟩ := names yes
    have eq := (ForestLine.Executable.Shelf.basis (s:=z.desk.shelf)
      (d:=z.desk.tag (conduit r xs) t d)).1
    refine ⟨eq.trans basis,v.priceSame eq ?_⟩
    intro i mi
    have offT : i≠t := fun e=>noT (e ▸ axes mi)
    have offD : i≠d := fun e=>noD (e ▸ axes mi)
    change (z.desk.s.fold (conduit r xs) t d).g.h i-z.desk.s.origin=_
    simp only [Book.fold,ite_eq_right offT,ite_eq_right offD]
  exact ⟨basis,v⟩

open Station (splitKey splitPool father dictionary remarks occupied forgetKey)
open BoardCalendar (orient itinerary)

theorem Roots.withPages (v : Roots sc u s) (h : Station sc u s w)
    (even : u.m%2=0) (free : Free u s.desk s.mark)
    (next : Station sc u (s.shift δ) (w.tick s.desk s.mark δ))
    (same : l.desk=s.desk) {L : List Nat} {mate : Nat→Nat} {mk : k∈w.cs}
    (fresh : (h.withPages l k mk δ L routes mate t d).result.spent=true→l.FreePair t d) :
    let out:=(h.withPages l k mk δ L routes mate t d).result.front
    out.desk.shelf.B=s.desk.shelf.B ∧ Roots sc u out := by
  let b := h.shiftBoard δ
  let base := bud h.board.w k
  let gate := s.desk.s.entry base
  let sender := father s.desk base
  let key := splitKey u w k
  let pool := splitPool u w k routes
  let q := bookTiles L (tip h.board.w k) gate key pool mate
  let p := (orient b k sender gate (q.mate q.t) mk).2
  let xs := itinerary q b k gate sender mk
  let cells := dictionary s w k q pool
  let names := remarks l base s.mark q pool (occupied w k key)
  let ledger := forgetKey (w.tick s.desk s.mark δ) k
  have shifted : Roots sc u (s.shift δ) := v.clock ⟨h,free,even⟩ δ
  have reset : Roots sc u next.freshen := shifted.freshen ⟨next,free,even⟩
  have price : (l.settle b δ).desk=next.freshen.desk :=
    next.freshSame (l:=l.tick δ) (by change l.desk.bump δ=s.desk.bump δ;rw [same])
  have prior := reset.postArm (b:=b) (m:=mk) (q:=q) (pool:=pool) (others:=cells)
    (r:=sender) (p:=p) (xs:=xs) (mark:=names) price
  have axes : ends (graph u)⊆l.desk.shelf.axes := by
    rw [same]
    exact fun _ m=>Desk.realAxis (h.armed.ready.table.part.subset m)
  exact prior.2.put (s:=s) (w:=ledger) (kids:=l.remaining b k mk q xs)
    (r:=sender) (p:=p) (xs:=xs) (t:=t) (d:=d) (routes:=routes) prior.1 axes fresh

theorem Roots.pull (v : Roots sc u s) (h : Station sc u s w)
    (even : u.m%2=0) (free : Free u s.desk s.mark)
    (closed : Closed s.desk.s.g s.desk.shelf.M)
    (timed : s.desk.timed (w.cap s.desk s.mark) sc=some δ) (pos : 0<δ)
    (same : l.desk=s.desk) {out : Pocket F P}
    (found : h.pull l a routes δ t d=some out)
    (fresh : out.result.spent=true→l.FreePair t d) :
    out.result.front.desk.shelf.B=s.desk.shelf.B ∧ Roots sc u out.result.front := by
  unfold Station.pull at found
  cases seen : w.winner s.desk s.mark with
  | none => simp [seen] at found
  | some k =>
    by_cases mk : k∈w.cs
    · simp only [seen,dite_eq_left mk,Option.some.injEq] at found
      subst out
      exact v.withPages h even free (h.advance closed timed pos) same fresh
    simp [seen,mk] at found

#print axioms Roots.freshen
#print axioms cascadeOrigin
#print axioms openStamp
#print axioms Roots.postArm
#print axioms Roots.put
#print axioms Roots.withPages
#print axioms Roots.pull
end PortChart.Exit
