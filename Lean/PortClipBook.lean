import PortClipCharge
import PortBirth
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! A creation books its own birth ticket. Record relabeling never
fabricates a new scan or query. The hypothesis that local-parent count
did not grow distinguishes a genuine birth from entering a child. -/
namespace PortClip
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortRoster (Layout Encoded Roster Shows)
open PortRoster.Stem (encode mark)
open PortRosterFuse (Staged clip)
open PortClipVacant (Pair Zero)
open ForestLine (Touch)
open PortPivot (Bid)
open PortBill (physical lines)
open PortFreshPairs (demand)
open PortFreshBank (Loaded Session Meter)
open PortRawPath (Resident)
open PortWalkPath (Prepared)
open PortLedger (Record)
open TensorBlocks (Table)
open ForestLine.Executable (Frontline Desk Shelf Clip Cutout)
open BoardCalendar (Log History)
open FiveStore (Store eval)
set_option maxHeartbeats 1250000
set_option maxRecDepth 5000

variable {F P : Type} {u : Input F P} {t : Table} {d : Bid} {x y z : Ctrl F P}
    {i j k n : Nat} {R C xs ys : List Nat} {r : Roster}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {z₀ z₁ : Record} {q b : Log F P} {sc : Scalars P}
  {L : Type} {A : L→Nat→F} {rs : List L} {E : List Nat} {f g : Frontline F P}
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {v : PortPrefix.Book F P} {s : Store F} {S : Labels}

open PortScanArena (Guard)
open RollKernel (Recipe)
open FiveBound (width)
open PortRankLedger (Added)
variable {l p : Nat}


open PortPrefix (Certified Extends size)
open PortTrace (Schedule)
open PortLedger (created Valid)
open FiveStore (Op)
open FiveStoreBudget (credit tick)
open PortPivotBook (held)
variable {o : Op F} {s₂ : Store F}

def Linked (u : Input F P) (v : PortPrefix.Book F P) (z : Record) :=
  ∃ h : Schedule (lines u.m u.n) (physical u.n) v.log,h.record=z

structure Renew (u : Input F P) (v : PortPrefix.Book F P) (z₀ z₁ : Record) : Prop where
  linked : Linked u v z₀
  grow : PortBirth.Grow z₀ z₁
  sameParent : z₀.inside.length=z₁.inside.length

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem Renew.up (h : Renew u v z₀ z₁) (actual : demand z₁=demand z₀+1) :
    created z₁=created z₀+1 := by
  have := h.sameParent
  unfold demand at actual
  omega

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem Renew.issue (h : Renew u v z₀ z₁) (valid : PortLedger.Valid (lines u.m u.n) z₁)
    (actual : demand z₁=demand z₀+1) (same : z₁.start=z₀.start)
    (one : credit o=1) (j : Nat) : Linked u (append v o j) z₁ := by
  obtain ⟨b,eq⟩ := h.linked
  subst z₀
  exact ⟨PortBirth.issue b valid same (h.up actual) h.grow o one,rfl⟩

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem Renew.source (h : Renew u v z₀ z₁) (valid : PortLedger.Valid (lines u.m u.n) z₁)
    (actual : demand z₁=demand z₀+1) (same : z₁.start=z₀.start) : Linked u v z₁ := by
  obtain ⟨b,eq⟩ := h.linked
  subst z₀
  exact ⟨PortBirth.rebind b valid same (by have := h.up actual;omega) h.grow,rfl⟩

omit [IntModule P] [LE P] [DecidableLE P] [DecidableEq P] [LT P] [Std.IsLinearOrder P]
    [Std.LawfulOrderLT P] [OrderedAdd P] [Field F] [DecidableEq F] in
theorem grows (v : PortPrefix.Book F P) (o : Op F) (j : Nat) :
    Extends v (append v o j) ∧ size v<size (append v o j) :=
  ⟨⟨rfl,⟨[o],rfl⟩,⟨[],(List.append_nil _ )⟩,⟨[],List.append_nil _⟩,⟨[],List.append_nil _⟩⟩,
    by simp only [append,size,List.length_append,List.length_cons,List.length_nil];omega⟩

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem Linked.certified (h : Linked u v z₀) (old : held u.n v s) : Certified u.m u.n v :=
  ⟨⟨h.choose⟩,s,old⟩

#print axioms Renew.issue
#print axioms Renew.source
#print axioms grows
#print axioms Linked.certified
end PortClip
