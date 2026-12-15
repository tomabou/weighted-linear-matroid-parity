import WordPriceMass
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


theorem discount (p : Nat × Nat → Lex P) (L : List Nat) (G : List (Nat × Nat)) (o : Lex P) :
    price (fun e => p e - if single L e then o else 0) G =
      price p G - price (fun _ => o) (G.filter (single L)) := by
  induction G with
  | nil =>
    change (0 : Lex P)=0-0
    grind
  | cons e G ih =>
    rw [List.filter_cons]
    change (p e - if single L e then o else 0)+price _ G=p e+price p G-_
    rw [ih]
    split
    · change p e-o+_ = _-(o+price (fun _ => o) (G.filter (single L)))
      grind
    grind

theorem marked (a : h.Contact sc u) (bounds : Weight π S sc u) (src : Tether π S u h.front)
    (m : g∈graph u) :
    π.Whole S (portion h.board.a (h.board.R++h.board.Z) g -
      if single (h.board.R++h.board.Z) g then h.front.desk.s.origin else 0) := by
  let C := h.board.R++h.board.Z
  by_cases one : single C g=true
  · obtain ⟨x,y,_,eq,l,r⟩ := (a.cards.twoLess a.phase.base.escrow a.phase.base.armed.ready
      a.collision a.distinct).1
    have on : g∈[x,y] := eq ▸ (List.mem_filter.mpr ⟨m,one⟩ : g∈(graph u).filter (single C))
    have split : single h.front.desk.shelf.B g=true := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at on
      rcases on with rfl|rfl
      · exact l
      exact r
    have off : g.2∉C := quietEnd a m split
    have fixed := a.phase.preserved m split (i:=g.1) (.inl rfl)
    have fact := src g m split _ (.inl rfl)
    rw [fixed] at fact
    have hit : g.1∈C := by simpa only [single,decide_eq_false off,Bool.xor_false,decide_eq_true_eq] using one
    rw [portion,ite_eq_left hit,ite_eq_right off,ite_eq_left one,
      show h.board.a g.1+0=h.board.a g.1 by grind]
    exact fact
  rw [ite_eq_right one,show portion h.board.a (h.board.R++h.board.Z) g - 0=portion h.board.a (h.board.R++h.board.Z) g by grind]
  by_cases yes : g.2∈C
  · have mem : g.1∈C := by
      by_cases m : g.1∈C
      · exact m
      simp [single,m,yes] at one
    rw [portion,ite_eq_left mem,ite_eq_left yes]
    exact charged a bounds m yes
  have no : g.1∉C := fun j => one (by simp [single,j,yes])
  rw [portion,ite_eq_right no,ite_eq_right yes,show (0:Lex P)+0=0 by grind]
  exact ⟨0,π.zero,Nat.zero_le _⟩

theorem contact (a : h.Contact sc u) (bounds : Weight π S sc u) (src : Tether π S u h.front) :
    π.Small (grand u*S) h.front.desk.s.origin := by
  have nd : (h.board.R++h.board.Z).Nodup :=
    ((List.sublist_append_left _ _).append (List.sublist_append_left _ _)).nodup a.exact.2.2.2.1
  have ndG : (ends (graph u)).Nodup := by
    rw [graph,PortController.fullLabels u a.phase.even];exact List.nodup_range
  have v := Axis.Whole.total (graph u)
    (fun g => portion h.board.a (h.board.R++h.board.Z) g -
      if single (h.board.R++h.board.Z) g then h.front.desk.s.origin else 0)
    (fun _ m => marked a bounds src m)
  obtain ⟨x,y,_,eq,_,_⟩ := (a.cards.twoLess a.phase.base.escrow a.phase.base.armed.ready
      a.collision a.distinct).1
  change π.Whole _ (price (fun g => portion h.board.a (h.board.R++h.board.Z) g -
      if single (h.board.R++h.board.Z) g then h.front.desk.s.origin else 0) (graph u)) at v
  change (graph u).filter (single (h.board.R++h.board.Z))=[x,y] at eq
  rw [discount,totalPortion _ nd ndG (fun _ t => (a.selectedReal.mp t).1),a.realCost,eq,
    lengthGraph a.phase.even] at v
  let o := h.front.desk.s.origin
  change π.Whole _ (0-(o+(o+0))) at v
  have z := v.neg
  rw [show -(0-(o+(o+0)))=o+o by grind] at z
  exact z.exact

#print axioms contact
end WordSize

