import WordPriceReset
import PortChartRoundEvent
namespace WordSize
open Lean.Grind ParityCode ParityPrice ParityGuard ParityProgressWitness ParityShieldPort
  PortChart.Exit ForestLine.Executable
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
set_option linter.unusedSectionVars false
variable {F P : Type} [IntModule P] [LE P] [DecidableLE P] [DecidableEq F] [Field F]
  {sc : Scalars P} {u : Input F P} {a : Desk F P} {s : Frontline F P}
  {w : Books P} {mark : Nat → Option Nat}
  {i j x y k d B S M A H n : Nat} {δ : Lex P} {π : Axis (Lex P)}

open ParityBud BoardWalk BoardCalendar PortPivot
open Station (splitKey splitPool father dictionary remarks occupied forgetKey)
open BoardCalendar (orient itinerary)
open RebuildMove (bud tip)
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {l z : Log F P} {xs : Legs} {r p t : Nat} {pool : Nat→Roster} {kids : List Nat}
  {routes : Nat→List Nat} {c : Cutout} {memo : Diary}


theorem Reprice.retire {q : Pocket F P} (split : q.Split sc u w routes t d) :
    Reprice u w q.result.book := by
  obtain ⟨pre,r,y,xs,app,_,_,_,_,_,skip,hot⟩ := split.detail
  cases test : q.result.spent with
  | false => rw [(skip test).2.1];exact Reprice.id
  | true =>
    obtain ⟨_,_,fr,_,bk,_⟩ := hot test
    rw [bk]
    exact Reprice.folder (fun _ m => Desk.realAxis (app.table.part.subset m)) fr

structure Reissue (a : Desk F P) (w : Books P) (s : Frontline F P) (v : Books P) : Prop where
  time : s.desk.s.origin=a.s.origin
  heights : ∀i,s.desk.s.g.h i=v.p i ∨ s.desk.s.g.h i=height w.sets w.cs v.p w.q i

theorem folder_value (a : Desk F P) (w : Books P) (c : Cutout) (t d i : Nat) :
    (w.folder a c t d).p i = if i=t then -a.s.g.h (a.s.mouth c)
        else if i=d then a.s.g.h (a.s.mouth c) else w.p i := by
  unfold Books.folder;split <;> rfl

theorem Reissue.put {v : Books P}
    (hours : z.desk.s.origin=a.s.origin)
    (rate : z.desk.s.g.h = height w.sets w.cs v.p w.q) :
    let out := (Pocket.put z mark pool v kids xs r p t d routes).result
    Reissue a w out.front out.book := by
  unfold Pocket.put Settlement.done
  split
  · refine ⟨hours,?_⟩
    intro i
    change (z.desk.s.fold (conduit r xs) t d).g.h i=(v.folder z.desk (conduit r xs) t d).p i ∨
      (z.desk.s.fold (conduit r xs) t d).g.h i=height w.sets w.cs (v.folder z.desk (conduit r xs) t d).p w.q i
    simp only [height,Book.fold,folder_value]
    split
    · exact .inl rfl
    split
    · exact .inl rfl
    exact .inr (congrFun rate i)
  exact ⟨hours,fun i => .inr (congrFun rate i)⟩

theorem Reissue.paid (h : Station sc u s w)
    (next : Station sc u (s.shift δ) (w.tick s.desk s.mark δ))
    (same : l.desk=s.desk) {L : List Nat} {mate : Nat→Nat} {mk : k∈w.cs} :
    let out := (h.withPages l k mk δ L routes mate t d).result
    Reissue (s.desk.bump δ) (w.tick s.desk s.mark δ) out.front out.book := by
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
  have price : (l.settle b δ).desk=next.freshen.desk :=
    next.freshSame (l:=l.tick δ) (by change l.desk.bump δ=s.desk.bump δ;rw [same])
  obtain ⟨_,height,origin⟩ := openStamp (l:=l.settle b δ) (b:=b) (m:=mk) (q:=q)
    (pool:=pool) (r:=sender) (p:=p) (xs:=xs)
  let a := (l.settle b δ).openNow b k mk q pool sender p xs
  change a.desk.s.g.h = _ at height
  change a.desk.s.origin = _ at origin
  rw [price] at height origin
  exact Reissue.put (z:=a.shade cells) (v:=ledger) (mark:=names) (pool:=cells)
    (kids:=l.remaining b k mk q xs) (r:=sender) (p:=p) (xs:=xs) (t:=t) (d:=d) (routes:=routes) origin height

theorem Reissue.release {storage : Nat→Nat→List Nat} {q : Pocket F P}
    {old : RoundState sc u s w routes storage}
    (tr : old.Release l δ t d k q) (e : old.Trigger δ) (same : l.desk=s.desk) :
    Reissue (s.desk.bump δ) (w.tick s.desk s.mark δ) q.result.front q.result.book := by
  have take := tr.cash
  simp only [Station.pull,tr.selected,dite_eq_left tr.mature.1,Option.some.injEq] at take
  rw [←take]
  have h := old.mounted.st
  exact Reissue.paid h (h.advance e.closed e.timed e.pos) same

#print axioms Reprice.retire
#print axioms Reissue.release
end WordSize
