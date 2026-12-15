import WordQuad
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
  {l a : Log F P} {δ : Lex P} {xs : Legs}
  {r p t d i j k : Nat} {pool : Nat→Roster} {mark : Nat→Option Nat} {kids : List Nat}
  {routes : Nat→List Nat} {c : Cutout} {memo : Diary}
  {q : Tiles} {b : RebuildLive.State F (Lex P)} {m : k∈b.w.keys}
open Station (splitKey splitPool father dictionary remarks occupied forgetKey)
open BoardCalendar (orient itinerary)

open ParityPriceRead ParityRoute
open PortController (grand)
variable {storage : Nat→Nat→List Nat} {old : RoundState sc u s w routes storage}
  {ls : List Nat} {f g : Nat→Int} {X Y : Lex P}


theorem put (pre : Lattice sc ls ⟨a.desk,mark,pool⟩ w) :
    let out := (Pocket.put a mark pool w kids xs r p t d routes).result
    Lattice sc ls out.front out.book := by
  unfold Pocket.put Settlement.done
  dsimp only
  split
  · exact pre.fold _ _ _
  exact pre

theorem Lattice.paid (pre : Lattice sc ls s w) (h : Station sc u s w) (value : Quad sc ls δ)
    (next : Station sc u (s.shift δ) (w.tick s.desk s.mark δ))
    (same : l.desk=s.desk) {L : List Nat} {mate : Nat→Nat} {mk : k∈w.cs} :
    let out := (h.withPages l k mk δ L routes mate t d).result
    Lattice sc ls out.front out.book := by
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

  have shifted := pre.clock value
  have held : Lattice sc ls ⟨(a.shade cells).desk,names,cells⟩ ledger := by
    refine ⟨shifted.toTable.forget k,?_,?_⟩
    · change Quad sc ls a.desk.s.origin
      rw [origin];exact shifted.origin
    intro i
    change Quad sc ls (a.desk.s.g.h i)
    rw [height]
    exact shifted.toTable.price i
  exact put (kids:=l.remaining b k mk q xs) (r:=sender) (p:=p) (xs:=xs) (t:=t) (d:=d)
    (routes:=routes) held

theorem Lattice.release {q : Pocket F P} (pre : Lattice sc (List.range (grand u)) s w)
    (tr : old.Release l δ t d k q) (e : old.Trigger δ) (same : l.desk=s.desk) :
    Lattice sc (List.range (grand u)) q.result.front q.result.book := by
  have take := tr.cash
  simp only [Station.pull,tr.selected,dite_eq_left tr.mature.1,Option.some.injEq] at take
  rw [←take]
  have h := old.mounted.st
  exact pre.paid h (pre.request e) (h.advance e.closed e.timed e.pos) same

variable {x y : Sheet F P} {D E : PortLedger.Record} {bill : Bill}
  {go : Rotor.Ready sc u x} {bs : List Bill}

def Safe (sc : Scalars P) (u : Input F P) (x : Sheet F P) :=
  Lattice sc (List.range (grand u)) x.line x.book

theorem Safe.event (pre : Safe sc u x) (tr : Rotor.Event go D y E bill) :
    Safe sc u y := by
  unfold Safe at *
  cases tr with
  | edit e _ => exact pre.next e
  | @join i j t d _ _ _ fr _ =>
    exact pre.respond (x.line.desk.indexedFork i j) t d
      (x.line.desk.route x.line.mark (x.line.desk.indexedFork i j))
  | rise => exact ⟨pre.toTable,pre.origin,pre.stored⟩
  | pulse _ trail _ pay =>
    have ready := pre.sweep trail
    exact ready.clock (ready.request pay.event)
  | release _ trail _ same _ evt _ old _ => exact (pre.sweep trail).release old evt same

theorem Safe.path (pre : Safe sc u x) (p : WordOrbit.Path go D y E bs) : Safe sc u y := by
  induction p with
  | nil => exact pre
  | cons h _ ih => exact ih (pre.event h.event)

theorem Safe.sender (pre : Safe sc u x) (go : Rotor.Ready sc u x) :
    ∃ o : Nat→Int, Tagged sc x.line.desk.s.ls x.line.desk.s.origin o ∧
      WordForest25.VectorStep (forest go) (values sc x.line.desk.s o) o ∧
      ∀ i : x.line.desk.s.Sender,
        Tagged sc x.line.desk.s.ls (x.line.desk.s.g.h i.val) (values sc x.line.desk.s o i) := by
  obtain ⟨o,init⟩ := pre.origin
  rw [←go.state.folios.correspon.labels] at init
  refine ⟨o,init,catalogue _ _,?_⟩
  intro i
  have rel := offset go.state.mounted.st.armed.ready.live.book i.property
  have y := joined init (joined rel rel)
  rw [show x.line.desk.s.origin+x.line.desk.s.origin +
    ((x.line.desk.s.g.h i.val-x.line.desk.s.origin)+(x.line.desk.s.g.h i.val-x.line.desk.s.origin)) =
    x.line.desk.s.g.h i.val + x.line.desk.s.g.h i.val by grind] at y
  unfold Tagged values height
  simp only [Int.two_mul]
  exact y

#print axioms Lattice.release
#print axioms Safe.path
#print axioms Safe.sender
end WordRelative
