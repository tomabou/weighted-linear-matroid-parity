import PortDeadlineStable
import FiveScanTree

/-! Bridge from one cached heap slot per real row cursor to the
sorted-merge semantics of FiveScanTree. The position tag affects only
the choice of cursor to advance; it does not change its deadline. -/
namespace PortLaneHeads
open Lean.Grind PortDeadlineTree
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable {K : Type} [LE K] [DecidableLE K] [Std.IsLinearOrder K]
variable {A : Type}

inductive Lanes (K A : Type) : Nat → Type where
  | leaf (slot : Nat) (remaining : List (K × A)) : Lanes K A 0
  | fork {d} (left right : Lanes K A d) : Lanes K A (d+1)

def Lanes.column : Lanes K A d → Route d → List (K × A)
  | .leaf _ rows, .here => rows
  | .fork a _, .left q => a.column q
  | .fork _ b, .right q => b.column q

def Lanes.slot : Lanes K A d → Route d → Nat
  | .leaf i _, .here => i
  | .fork a _, .left p => a.slot p
  | .fork _ b, .right p => b.slot p

def Lanes.heads : Lanes K A d → Tree K d
  | .leaf i s => .leaf (s.head?.map fun a => (a.1,i))
  | .fork a b =>
    let p := a.heads
    let q := b.heads
    .fork (choose p.best q.best) p q

def Lanes.advance : Lanes K A d → Route d → Lanes K A d
  | .leaf i xs, .here => .leaf i xs.tail
  | .fork a b, .left p => .fork (a.advance p) b
  | .fork a b, .right p => .fork a (b.advance p)

theorem Lanes.valid (x : Lanes K A d) : x.heads.Valid := by
  induction x with
  | leaf => trivial
  | fork _ _ il ir => exact ⟨rfl,il,ir⟩

theorem Lanes.at (x : Lanes K A d) (p : Route d) :
    x.heads.at p=(x.column p).head?.map (fun a => (a.1,x.slot p)) := by
  induction x with
  | leaf => cases p;rfl
  | fork _ _ il ir =>
    cases p with
    | left p => exact il p
    | right p => exact ir p

theorem Lanes.advanceHeads (x : Lanes K A d) (p : Route d) :
    (x.advance p).heads=
      (x.heads.set p ((x.column p).tail.head?.map fun a => (a.1,x.slot p))).1 := by
  induction x with
  | leaf => cases p;rfl
  | fork _ _ il ir =>
    cases p with
    | left p => simp only [Lanes.advance,Lanes.heads,Lanes.column,Lanes.slot,Tree.set,il]
    | right p => simp only [Lanes.advance,Lanes.heads,Lanes.column,Lanes.slot,Tree.set,ir]

theorem Lanes.first (x : Lanes K A d) {due : K} {i : Nat}
    (best : x.heads.best=some (due,i)) :
    ∃ p a, (x.column p).head?=some (due,a) ∧ x.slot p=i ∧
      ∀ q k z, (x.column q).head?=some (k,z) → due≤k := by
  obtain ⟨p,found⟩ := x.heads.best_present x.valid best
  rw [Lanes.at] at found
  cases h : (x.column p).head? with
  | none => simp [h] at found
  | some aa =>
    have id : (aa.1,x.slot p)=(due,i) := by simpa [h] using found
    refine ⟨p,aa.2,?_,congrArg Prod.snd id,?_⟩
    · have e := congrArg Prod.fst id
      rw [←show aa.1=due from e]; exact h
    · intro q k z hit
      have hq : x.heads.at q=some (k,x.slot q) := by simp [Lanes.at,hit]
      obtain ⟨r,h,le⟩ := x.heads.best_good x.valid q hq
      have rr : (due,i)=r := Option.some.inj (best.symm.trans h)
      have eq := congrArg Prod.fst rr
      change due=r.1 at eq
      change r.1≤k at le
      rw [eq]; exact le

#print axioms Lanes.advanceHeads
#print axioms Lanes.first
end PortLaneHeads
