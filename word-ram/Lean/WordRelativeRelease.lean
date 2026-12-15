import WordRelative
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
  {l a : Log F P} {δ : Lex P} {xs : Legs}
  {r p t d i j k : Nat} {pool : Nat→Roster} {mark : Nat→Option Nat} {kids : List Nat}
  {routes : Nat→List Nat} {c : Cutout} {memo : Diary}
  {q : Tiles} {b : RebuildLive.State F (Lex P)} {m : k∈b.w.keys}
open Station (splitKey splitPool father dictionary remarks occupied forgetKey)
open BoardCalendar (orient itinerary)

/-- All old senders preserve their scalar offsets, not only real split lines. -/
structure Moves (s z : Book P) (δ : Lex P) : Prop where
  origin : z.origin=s.origin-δ
  plus : ∀ i, s.g.role i=.plus → z.g.h i=s.g.h i-δ

theorem payout {v : Books P}
    (same : l.desk=s.desk) (st : Station sc u s v)
    (before : Moves s.desk.s a.desk.s δ)
    (names : (Pocket.put a mark pool w kids xs r p t d routes).result.spent=true → l.FreePair t d) :
    Moves s.desk.s
      (Pocket.put a mark pool w kids xs r p t d routes).result.front.desk.s δ := by
  change (Settlement.done a mark pool w kids xs r p t d).spent=true→_ at names
  rw [Settlement.spentDone] at names
  unfold Pocket.put Settlement.done
  split
  next yes =>
    obtain ⟨noT,noD,_⟩ := names yes
    refine ⟨before.origin,?_⟩
    intro i pos
    have mi : i ∈ l.desk.shelf.axes := by rw [same]; exact st.armed.ready.live.live pos
    have offT : i≠t := fun e=>noT (e ▸ mi)
    have offD : i≠d := fun e=>noD (e ▸ mi)
    change (a.desk.s.fold (conduit r xs) t d).g.h i=_
    simp only [Book.fold,ite_eq_right offT,ite_eq_right offD]
    exact before.plus i pos
  exact before

theorem paid (h : Station sc u s w)
    (next : Station sc u (s.shift δ) (w.tick s.desk s.mark δ))
    (same : l.desk=s.desk) {L : List Nat} {mate : Nat→Nat} {mk : k∈w.cs}
    (fresh : (h.withPages l k mk δ L routes mate t d).result.spent=true→l.FreePair t d) :
    Moves s.desk.s (h.withPages l k mk δ L routes mate t d).result.front.desk.s δ := by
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
  have held : Moves s.desk.s (a.shade cells).desk.s δ := by
    refine ⟨origin,?_⟩
    intro i pos
    change a.desk.s.g.h i = _
    rw [height]
    have eq := (next.exposure (l:=init (s.shift δ).desk) rfl).sender
      next.armed.ready.live.book (i:=i) pos
    exact eq.trans (Book.bumpSend pos)
  exact payout (mark:=names) (pool:=cells) (kids:=l.remaining b k mk q xs)
    (r:=sender) (p:=p) (xs:=xs) (t:=t) (d:=d) (routes:=routes) same h held fresh


theorem release {storage : Nat→Nat→List Nat} {q : Pocket F P}
    {old : RoundState sc u s w routes storage}
    (tr : old.Release l δ t d k q) (e : old.Trigger δ) (same : l.desk=s.desk)
    (fresh : q.result.spent=true→l.FreePair t d) :
    Moves s.desk.s q.result.front.desk.s δ := by
  have take := tr.cash
  simp only [Station.pull,tr.selected,dite_eq_left tr.mature.1,Option.some.injEq] at take
  rw [←take] at fresh ⊢
  have h := old.mounted.st
  exact paid h (h.advance e.closed e.timed e.pos) same fresh

#print axioms paid
#print axioms release
end WordRelative
