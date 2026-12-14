import PortArmPeek
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Composing real marked-owner write-through with a collision.
No logical matrix or truth table for `Clip.inside` is an input. -/
namespace PortClip
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortRoster (Layout Encoded Roster Shows)
open PortRoster.Stem (encode)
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

open PortScanArena (Guard Arena mark)
open RollKernel (Recipe)
open FiveBound (width)
open PortRankLedger (Added)
variable {l p R : Nat}


open PortArm (Directory Marked Window)
open StencilPort (header)

abbrev ReadyArms (u : Input F P) (R : Nat) (x : Ctrl F P)
    (q : Log F P) (f : Frontline F P) (i j : Nat) :=
  Marked (mark u.n R) (physical u.n) x q.desk.s (f.desk.indexedFork i j)

abbrev Owners (u : Input F P) (R : Nat) (y : Ctrl F P) (q : Log F P) :=
  Directory (mark u.n R) (physical u.n) y q.desk.s

omit [DecidableLE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem Collision.move (h : Collision t u d S v s x r q k ys z₀ z₁ sc A rs E f i j)
    (ar : Arena t u R x) (w : Window t u R x y) :
    Collision t u d S v s y r q k ys z₀ z₁ sc A rs E f i j :=
  ⟨w.protected.prepared ar h.start,w.protected.session ar h.session,h.meet,h.root,h.dir,
    h.valid,h.actual,h.same,(w.arg ar 24 (by decide) (by decide)).trans h.pointer,h.zero⟩

structure Bound (t : Table) (u : Input F P) (R : Nat) (x y : Ctrl F P) : Prop where
  arena : Arena t u R y
  alloc : x.index (header t+1)≤y.index (header t+1)
  preserve : ∀ i,PortFreshBank.top t u≤i→i<x.index (header t+1)→
    i<mark u.n R ∨ PortArm.limit (mark u.n R) (physical u.n)≤i→y.index i=x.index i

omit [IntModule P] [LE P] [DecidableLE P] [DecidableEq P] [LT P]
    [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] [Field F] [DecidableEq F] in
theorem assemble (ar : Arena t u R x) (w : Window t u R x y) (g : Guard t u y z) :
    Bound t u R x z := by
  have cap := (w.protected.strong ar.above).1
  have hi := PortFreshBank.before t u
  have endQ : positions t u=queueBase t u+2*physical u.n := rfl
  refine ⟨g.keep (w.protected.arena ar),by rw [←cap];exact g.baseOk,?_⟩
  intro i lo h e
  unfold PortFreshBank.top at lo
  exact (g.fixed _ lo (by omega)).trans (w.keep _ (by omega) (by omega) e)

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem entry (h : Collision t u d S v s x r q k ys z₀ z₁ sc A rs E f i j)
    (ar : Arena t u R x) (fused : ReadyArms u R x q f i j) :
    ∃ y, Runs sc u (PortArm.apply t) x y (PortArm.cost (physical u.n)) ∧ Window t u R x y ∧
      Collision t u d S v s y r q k ys z₀ z₁ sc A rs E f i j ∧
      mask t u (site q f i j k).inside y ∧ Owners u R y (step q f i j k) := by
  obtain ⟨y,c,w,bit,o⟩ := PortArm.applyRun sc h.start.loaded.space h.start.loaded.stored ar
    h.start.resident.buffer.live.factors.dim fused
  exact ⟨y,c,w,h.move ar w,bit,o⟩

#print axioms Collision.move
#print axioms assemble
#print axioms entry
end PortClip
