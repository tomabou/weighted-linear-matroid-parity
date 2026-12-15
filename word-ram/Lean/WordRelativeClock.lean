import WordRelativeEvent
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
open Reopen.Gauge
open PortController (grand)
variable {storage : Nat→Nat→List Nat} {old : RoundState sc u s w routes storage}
  {ls : List Nat} {f g : Nat→Int} {X Y : Lex P}

def Tagged (sc : Scalars P) (ls : List Nat) (X : Lex P) (f : Nat→Int) :=
  Enc sc (X+X) (code f ls)

theorem negative (v : Enc sc X (code f ls)) :
    Enc sc (-X) (code (fun i => -f i) ls) := by
  have eq : code (fun i => -f i) ls = -code f ls := by
    clear v
    induction ls with
    | nil => rfl
    | cons i ls ih => rw [ParityRoute.code,ParityRoute.code,ih];omega
  rw [eq];exact ParityPriceRead.neg sc v

theorem joined (v : Enc sc X (code f ls)) (u0 : Enc sc Y (code g ls)) :
    Enc sc (X+Y) (code (fun i => f i + g i) ls) := by
  rw [ParityChain.code_add _ _ f g (fun _ _ => rfl)]
  exact ParityPriceRead.add sc v u0

theorem offset {s : Book P} (h : s.Catalogue sc) (m : s.g.role i=.plus) :
    Enc sc (s.g.h i-s.origin) (code (relative sc s i) s.ls) := by
  let x : s.Sender := ⟨i,m⟩
  rw [show relative sc s i=h.tree.digit x from funext (exact h x)]
  exact h.tree.encode h.equation x

theorem crossing {s : Book P} (h : s.Catalogue sc) (x y : s.Sender)
    (tick : s.g.h x.val + s.g.h y.val = δ+δ) :
    let pay := fun i => -(relative sc s x.val i + relative sc s y.val i)
    Tagged sc s.ls (s.origin-δ) pay ∧ ∀i, -4 ≤ pay i ∧ pay i ≤ 4 := by
  have e := negative (joined (offset h x.property) (offset h y.property))
  rw [show -((s.g.h x.val - s.origin)+(s.g.h y.val - s.origin)) =
    (s.origin-δ)+(s.origin-δ) by grind] at e
  refine ⟨e,?_⟩
  intro i
  dsimp only
  rw [exact h x,exact h y]
  have a := h.tree.bounded x i
  have b := h.tree.bounded y i
  omega

theorem change (e : Tagged sc ls X f) (post : Tagged sc ls (X-Y) g) :
    Tagged sc ls Y (fun i => f i + -g i) := by
  have r := joined e (negative post)
  rw [show (X+X) + -((X-Y)+(X-Y)) = Y+Y by grind] at r
  exact r

theorem naked (h : Station sc u s w) (pos : s.desk.s.g.role i = .plus)
    (tag : s.mark (s.desk.s.g.block i)=some i) : s.desk.s.g.h i=w.p i := by
  have clear := (h.escrow.marks _ _ tag).2.2
  have zero : ParityShieldPort.depth w.sets w.q w.cs i=0 := by
    generalize w.cs = ys at *
    induction ys with
    | nil => rfl
    | cons k ys ih =>
      rw [ParityShieldPort.depth,clear _ List.mem_cons_self,ih
        (fun j hm => clear j (List.mem_cons_of_mem _ hm))]
      simp;grind
  rw [h.escrow.ledger.prices i (h.armed.ready.live.book.candidate pos),
    ParityProgressWitness.height,zero];grind

theorem cap (old : RoundState sc u s w routes storage) (mature : Mature s w δ k) :
    ∃ v : Nat → Int, Tagged sc s.desk.s.ls (s.desk.s.origin-δ) v ∧
      ∀ i, -8 ≤ v i ∧ v i ≤ 8 := by
  obtain ⟨mk,fall,due⟩ := mature
  have h := old.mounted.st
  let B := Reopen.bud w k
  let T := Reopen.tip w k
  have tag : s.mark (s.desk.s.g.block B)=some B ∧ s.desk.s.g.role B=.plus := h.flag mk fall
  have eq := naked h tag.2 tag.1
  have sum : w.p B + w.p T = w.q k := by
    have val := h.escrow.due k mk
    unfold B T Reopen.bud Reopen.tip
    split <;> grind
  have active := h.armed.ready.live.book
  obtain ⟨disc,position⟩ := old.folios.indexed k mk
  have tipPrice := position.fact.total
  rw [← old.folios.correspon.labels] at tipPrice
  have rel := offset active tag.2
  have combined := joined tipPrice (negative (joined rel rel))
  change Enc sc (-(w.p T + w.p T) + -((s.desk.s.g.h B - s.desk.s.origin) +
    (s.desk.s.g.h B - s.desk.s.origin))) _ at combined
  rw [show -(w.p T + w.p T) + -((s.desk.s.g.h B - s.desk.s.origin) +
    (s.desk.s.g.h B - s.desk.s.origin)) = (s.desk.s.origin-δ)+(s.desk.s.origin-δ) by grind] at combined
  refine ⟨_,combined,?_⟩
  intro i
  let x : s.desk.s.Sender := ⟨B,tag.2⟩
  have bound : -2 ≤ relative sc s.desk.s B i ∧ relative sc s.desk.s B i ≤ 2 := by
    rw [show B=x.val from rfl,exact active x]
    exact active.tree.bounded x i
  have sign := position.fact.chart.signs i
  rcases position.fact.chart.span i with q|q|q <;> omega

#print axioms cap
#print axioms crossing
#print axioms change
end WordRelative
