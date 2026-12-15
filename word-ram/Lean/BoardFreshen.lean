import BoardCeilingJourney
/-!
# Reprice a normalized station from its true dual

This changes no port, stem, owner, parent, role, mark, matrix or cut.
Every sleeping roster certificate remains valid because every advertised
port of an idle roster is itself idle. Every entry or sender used by
the active forest is a candidate.
-/
namespace PortChart.Exit.Station
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
  RebuildGeometry RebuildLive RebuildRetire RebuildBorder RebuildGraftDual
  RebuildMachine BoardCalendar
open RebuildMove (bud tip)
open ForestLine (Touch)
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {s : Frontline F P} {w : Books P}
  {i j k g r e p t d : Nat} {l : Log F P} {δ : Lex P}
  (h : Station sc u s w)
include h

def freshen (h : Station sc u s w) : Frontline F P :=
  {s with desk := ((init s.desk).recolor (BoardHeight.h h.board)).desk}

theorem refreshed : Station sc u h.freshen w := by
  have live := h.armed.ready.live
  have agree := h.exposure (l:=init s.desk) rfl
  have escrow := h.escrow
  refine ⟨⟨⟨agree.live live,h.armed.ready.side,h.armed.ready.table,?_,?_⟩,h.armed.quiet⟩,
    ⟨⟨escrow.layout,⟨escrow.loc.scope,escrow.loc.block⟩,escrow.unique,escrow.whole,escrow.inner,escrow.real,escrow.own,escrow.marks⟩,escrow.ff,escrow.due,
      ⟨escrow.ledger.nonneg,escrow.ledger.bare,fun _ _ => rfl,escrow.ledger.dual⟩,
      fun _ _ _ => rfl⟩,h.shield,⟨h.ports.cover,h.ports.top,h.ports.sweep⟩,⟨h.plain.root,h.plain.tiny,h.plain.align⟩⟩
  · intro i r si pa
    have slot := h.armed.ready.active _ _ si pa
    change (match s.mark (s.desk.s.g.block i) with
      | none => h.freshen.desk.Lone (s.desk.s.g.block i)
      | some d => h.freshen.desk.spareBud d ∧
        (s.desk.s.entry i = d ∨ (d = i ∧ h.freshen.desk.s.ReverseAt sc i)))
    cases eq : s.mark (s.desk.s.g.block i) with
    | none => rw [eq] at slot;exact slot
    | some d =>
      rw [eq] at slot
      refine ⟨slot.1,slot.2.imp_right ?_⟩
      rintro ⟨e,n,back⟩
      exact ⟨e,n,agree.reverse live.book back⟩
  intro i mi idle
  obtain ⟨rest,site,act⟩ := h.armed.ready.rest i mi idle
  refine ⟨⟨rest.apart,rest.active,rest.live,?_⟩,site,?_⟩
  · obtain ⟨n,eq,normal,tag⟩ := rest.node
    refine ⟨n,eq,normal,?_⟩
    intro y name
    have peq (x : Nat) (live : (s.pool i).site x) :
        h.freshen.desk.s.g.h x = s.desk.s.g.h x :=
      (h.escrow.passive x (rest.live _ live).1 (h.armed.quiet _ mi idle x live)).symm
    rw [peq y (.inr ((eq _).mp name)),peq (h.freshen.pool i).stem (.inl rfl)]
    exact tag y name
  change (match s.mark (s.desk.s.g.block i) with
    | none => h.freshen.desk.Lone (s.desk.s.g.block i)
    | some d => h.freshen.desk.spareBud d ∧ d = (s.pool i).stem)
  cases e : s.mark (s.desk.s.g.block i) <;> rw [e] at act <;> exact act

theorem lowered (same : l.desk=s.desk) (prior : Ceiling s.desk w) :
    Adjust sc l (l.recolor (BoardHeight.h h.board)) := by
  apply Adjust.lower
  intro i mi
  rw [same] at mi ⊢
  exact prior i mi

theorem freshSame (same : l.desk=s.desk) :
    (l.recolor (BoardHeight.h h.board)).desk=h.freshen.desk := by
  simp only [Log.recolor,init,freshen,same]

#print axioms refreshed
#print axioms lowered
#print axioms freshSame
end PortChart.Exit.Station
