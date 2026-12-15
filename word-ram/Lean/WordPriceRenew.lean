import WordPriceWindow
namespace WordSize
open Lean.Grind ParityCode ParityPrice ParityGuard ParityProgressWitness ParityShieldPort
  PortChart.Exit ForestLine.Executable
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
set_option linter.unusedSectionVars false
variable {F P : Type} [IntModule P] [LE P] [DecidableLE P] [DecidableEq F] [Field F]
  {sc : Scalars P} {u : Input F P} {a : Desk F P} {s : Frontline F P}
  {w : Books P} {mark : Nat → Option Nat}
  {i j k d t B S M A H n : Nat} {δ : Lex P} {π : Axis (Lex P)}

variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {z : Frontline F P} {v : Books P} {c : Cutout}

open ParityBud BoardWalk RoundState RoundState.Rotor Reopen
open PortController (span grand)
variable {x y e : Sheet F P} {D E : PortLedger.Record} {bill : Bill}
  {go : Rotor.Ready sc u x} {bs : List Bill} {T : Nat}

open ParityDefect (single)
variable {L : List Nat} {h : Harvest F P} {g : Nat × Nat}
open ParityPriceDigits (count)



open Reopen.Gauge Reopen.Gauge.Heritage

variable {routes : Nat → List Nat}

theorem Window.transferred (a : h.Restart sc u routes) (wt : Weight π S sc u)
    (pre : Window π M B h.front h.ledger)
    (mem : i∈(h.restarted u routes).desk.shelf.axes) :
    π.Small (M+2*(grand u*S)) ((reserve h.board).p i) := by
  have v := a.present.base
  have order := (v.armed.ready.table.part.append_right (ends (reserve h.board).ds)).trans
    v.escrow.layout.order.symm
  rcases List.mem_append.mp (order.mem_iff.mpr mem) with real|dummy
  · have old := pre.raw i (realAxis a.contact.phase.base real)
    rcases (Reprice.augmentation a.contact).real i real with eq|eq
    · rw [eq];exact old.mono (by omega)
    rw [eq];exact old.neg.mono (by omega)
  obtain ⟨e,me,who⟩ := ParityTight.ends_iff.mp dummy
  obtain ⟨k,memk,rfl⟩ := List.mem_map.mp me
  have mk : k∈h.board.cs := a.contact.annotation.rosterOrder.mem_iff.mp memk
  have ax := a.contact.phase.base.escrow.axes mk
  have price := deltaTipContact a.contact mk
  have cost := (cutCost a.contact wt mk).small
  rw [show grand u*S+grand u*S=2*(grand u*S) by omega] at cost
  have atTip : i=tip (reserve h.board) k ∨ i=Reopen.bud (reserve h.board) k := by
    unfold tip Reopen.bud
    split <;> grind
  rcases atTip with rfl|rfl
  · rw [price]
    apply Axis.Small.add _ cost
    apply pre.raw
    unfold tip
    split <;> exact (by first | exact ax.1 | exact ax.2)
  have old := ((Docket.originalContact a.contact).both mk).2.2
  have now := ((Docket.vault a.contact.vault).both memk).2.2
  have same : (reserve h.board).q k=h.ledger.q k := rfl
  rw [show (reserve h.board).p (Reopen.bud (reserve h.board) k)=
    h.ledger.p (Reopen.bud h.ledger k)-ParityBud.price h.board.a (h.cutReal k) by grind only]
  apply Axis.Small.sub _ cost
  apply pre.raw
  unfold Reopen.bud
  split <;> exact (by first | exact ax.1 | exact ax.2)

theorem Window.renew (a : x.harvest.Restart sc u x.routes) (wt : Weight π S sc u)
    (pre : Window π M B x.line x.book) (count : x.book.cs.length≤2*grand u) :
    Window π (M+2*(grand u*S)+(2*grand u)*B) B (x.reenter sc u).line (x.reenter sc u).book := by
  let w := reserve x.harvest.board
  let y := x.reenter sc u
  have old := Compact.Indexed.station a.present.base a.present.even
  have order := a.contact.annotation.rosterOrder
  have cap : y.book.cs.length ≤ 2*grand u := by
    change (w.cs.map (Compact.cut w).put).length≤_
    rw [List.length_map]
    exact Nat.le_trans (Nat.le_of_eq order.length_eq) count
  have raw (i) (m : i∈y.line.desk.shelf.axes) : π.Small (M+2*(grand u*S)) (y.book.p i) := by
    change i∈(Compact.chart (Compact.axis (span u) w) (x.harvest.restarted u x.routes).desk.shelf).axes at m
    rw [old.preserves.axes] at m
    exact Window.transferred a wt pre ((Compact.axis (span u) w).inverse.mp m)
  have fee (k) (m : k∈y.book.cs) : π.Small B (y.book.q k) := by
    have j := (Compact.cut w).inverse (j:=k) (L:=w.cs)
    exact pre.face _ (order.mem_iff.mp (j.mp m))
  exact ⟨fun i mi => (raw i mi).mono (by omega),fee,
    fun i mi => (raw i mi).sub (depthFee (w:=y.book) (i:=i) cap fee)⟩

#print axioms Window.transferred
#print axioms Window.renew
end WordSize
