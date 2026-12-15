import PortChartEager
import PortChartMotionArrive

/-! Strict (non-clock) parent shear is a full-state operation. Even the complete tight matrix, not merely a distinguished internal corner, remains pointwise fixed. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {i j k l r t b d : Nat}


namespace Exit
open ForestLine.Executable (Book Desk Fork Cutout Clip)
open ParityProgressWitness (height)
open ParityPivotDual (col)
open ParityOptimal (pop_append dummy_price)
variable {a : Desk F P} {mark : Nat → Option Nat} {c : Cutout}

open ParityGuard (Role move)
open ParityShieldPort (depth)
open ForestLine (Touch)
open ForestLine.Executable (Frontline)
variable {w : Books P} {δ : Lex P}

open ForestLine.Executable.Desk (Response)
open ParityGuard (Closed)
open ParityDefect (single defect)
variable {s z y : Frontline F P} {u₁ u₂ : Books P} {response : Response}

open ForestLine.CutShear (Prices)
variable [Std.IsLinearOrder P] [OrderedAdd P]
namespace Sweeper

def erase (s : Frontline F P) (i r : Nat) : Frontline F P :=
  {s with desk := s.desk.scrub i r}

variable (h : Station sc u s w) (p : s.desk.Eager i r)
  (key : s.mark (s.desk.s.g.block i)=some (s.desk.s.entry i))
include h p key

omit [Std.IsLinearOrder P] [OrderedAdd P] in
theorem bud : s.desk.spareBud (s.desk.s.entry i) := by
  have v := h.armed.ready.active i r p.plus p.parent
  rw [key] at v
  exact v.1

theorem debit : Prices w.sets w.q w.cs w.p (s.desk.s.entry i) i ∧
    height w.sets w.cs w.p w.q (s.desk.s.entry i)<height w.sets w.cs w.p w.q i := by
  have v := h.armed.ready.live
  have l := h.escrow.ledger
  have less : height w.sets w.cs w.p w.q (s.desk.s.entry i) <
      height w.sets w.cs w.p w.q i := by
    rw [Book.entry,←l.prices _ (v.book.entrance p.plus p.parent).1,←l.prices _ (v.book.candidate p.plus)]
    exact p.gap v
  refine ⟨⟨l.nonneg,?_,by grind only⟩,less⟩
  intro k m on
  rw [(h.escrow.marks _ _ key).2.2 k m] at on
  contradiction

theorem allTight {k l : Nat} (eq : sep w.sets w.q w.cs k l = w.p k + w.p l) :
    (erase s i r).desk.shelf.M k l=s.desk.shelf.M k l := by
  obtain ⟨pr,strict⟩ := debit h p key
  have gap : sep w.sets w.q w.cs (s.desk.s.entry i) i < w.p i - w.p (s.desk.s.entry i) := by
    rw [ParityShieldPort.diff pr.nested]
    unfold ParityProgressWitness.height at strict
    grind only
  have protect (j : Nat) (nz : s.desk.shelf.M j (s.desk.s.entry i)≠0)
      (equal : sep w.sets w.q w.cs j i = w.p j + w.p i) : False := by
    have tr := ForestLine.CutShear.triangle (S:=w.sets) pr.nonneg j (s.desk.s.entry i) i
    have df := h.escrow.ledger.dual _ _ nz
    grind only
  apply Classical.byContradiction
  intro delta
  rcases Desk.scrubDiff (a:=s.desk) (r:=r) (y:=i) delta with ⟨rfl,nz⟩|⟨rfl,nz⟩
  · exact protect _ nz eq
  have tr := ForestLine.CutShear.triangle (S:=w.sets) pr.nonneg l (s.desk.s.entry k) k
  have df := h.escrow.ledger.dual _ _ nz
  rw [ParityTight.sep_symm] at df eq
  grind only

theorem remain : Station sc u (erase s i r) w := by
  have a := h.armed.ready
  have v := a.live
  have e := h.escrow
  have l := e.ledger
  have held := ForestLine.CutShear.Prices.preserved (e:=s.desk.clearOp i r)
    (debit h p key).1 l.dual
  refine ⟨⟨⟨p.ready v a.side,a.side,p.scrubGrounded v a.side a.table (bud h p key),a.active,?_⟩,
    h.armed.quiet⟩,⟨⟨e.layout,⟨e.loc.scope,e.loc.block⟩,e.unique,e.whole,e.inner,e.real,e.own,
    e.marks⟩,e.ff,e.due,⟨l.nonneg,l.bare,l.prices,held⟩,e.passive⟩,?_,h.ports.scrub _ _,
    h.plain.scrub e.toNetwork key _⟩
  · intro j m idle
    obtain ⟨z,b,q⟩ := a.rest j m idle
    refine ⟨⟨z.apart,z.active,z.live,z.node⟩,b,?_⟩
    change match s.mark (s.desk.s.g.block j) with
      | none => s.desk.Lone (s.desk.s.g.block j)
      | some d => s.desk.spareBud d ∧ d = (s.pool j).stem
    exact q
  exact fun _ _ hit out=>h.shield.through (e:=s.desk.clearOp i r)
    (v.book.entrance p.plus p.parent).2 (v.book.candidate p.plus) hit out

#print axioms allTight
#print axioms remain
end Sweeper
end Exit
end PortChart
