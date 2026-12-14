import BoardLatchSides
import BoardLatchCharge
import BoardLatchKept
import BoardLatchPorts
/-!
# Closing an unsealed normal fork on a normalized desk

The detour's own fork is used immediately, not the result of a
fresh global meet search. This includes the unary case.
-/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ForestLine.Executable BoardCalendar PortPivot
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {u : Input F P} {s : Frontline F P} {sc : Scalars P} {w : Books P}

open ForestLine.Executable.Desk (Response)
variable {i j r t d : Nat} {c : Cutout}
  [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  [DecidableEq P]

def latch (s : Frontline F P) (c : Cutout) (t d : Nat) : Frontline F P :=
  ⟨s.desk.clip c t d,Response.fuse.next s.desk c d s.mark,s.pool⟩

namespace Turnstile
variable (h : Turnstile sc u s w)
  (tree : Fork h.corner.family i j c) (stem : s.desk.s.before c=some r)
  (fresh : s.desk.shelf.Fresh (s.desk.tag c t d))
include h tree stem fresh
local notation "A" => (s.desk)
local notation "New" => (latch s c t d)
local notation "M" => (w.folder s.desk c t d)

omit [DecidableEq P] in
theorem freeAfter : Free u (New).desk (New).mark := by
  intro line m one
  change ParityDefect.single ((A).shelf.applyClip ((A).tag c t d)).B line=true at one
  rw [((A).shelf.basis _).1] at one
  have net := h.escrow.toNetwork
  have root := (net.sourceRole h.table h.side h.plain h.free m one).2.2
  have avoid := offRoot (a:=(A)) tree rfl stem root
  have plan := h.corner.book.plan (b:=h.corner.family) rfl rfl tree (h.corner.free fresh)
  have mi := (net.realAxes h.table m).1
  change Response.fuse.next (A) c d s.mark (((A).clip c t d).s.g.block line.1)=none
  rw [(Band.untouched (mark:=s.mark) fresh plan mi avoid).1,Band.retained plan avoid]
  exact h.free _ m one

omit [DecidableEq P] in
theorem stockAfter : SleepingStock (New) (M) := by
  have net := h.escrow.toNetwork
  have plan := h.corner.book.plan (b:=h.corner.family) rfl rfl tree (h.corner.free fresh)
  exact ⟨⟨h.stock.cab.top.folder net.loc fresh,
    h.stock.cab.kept.latched net h.corner (units:=h.corner.family) rfl tree fresh⟩,
    h.stock.vault.folded net fresh plan stem,
    h.stock.prior.folded net fresh stem,
    h.stock.mass.folded net fresh plan stem⟩

theorem fold (apart : ParityGuard.Outside (A).s.g i j)
    (tie : (A).s.g.h i + (A).s.g.h j=0) :
    Mounted sc u (New) (M) ∧ (New).desk.meet=none := by
  have v := h.corner
  have plan := v.book.plan (b:=v.family) rfl rfl tree (v.free fresh)
  have net := h.escrow.toNetwork
  obtain ⟨live,clear⟩ := v.clipped (u:=v.family) rfl rfl tree apart tie fresh
  have ready : (New).Armed sc (normalized u) u.rows (ends (graph u)) :=
    ⟨⟨live,v.oriented h.side (u:=v.family) rfl tree fresh,h.table.extend fresh,
       h.active.latched v plan fresh,h.rest.folded plan fresh⟩,h.quiet.applied (response:=.fuse) h.rest fresh⟩
  exact ⟨⟨⟨ready,h.escrow.latched fresh h.table v (v:=v.family) rfl rfl tree,
      h.shield.latched v (v:=v.family) rfl rfl tree fresh,
      Band.looseFolded fresh plan stem net h.ports v,
      Band.loosePlain fresh plan stem v live h.plain (v:=v.family) rfl tree net h.table⟩,
    h.freeAfter tree stem fresh,h.stockAfter tree stem fresh⟩,clear⟩

#print axioms freeAfter
#print axioms stockAfter
#print axioms fold
end Turnstile
end PortChart.Exit

