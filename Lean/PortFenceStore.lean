import PortFenceStep
import PortIndexBankPass

/-! Forest storage invariant tracks a protected outside interval. -/
namespace PortFence
open PortIndexFootprint (Safe)
variable {fr : Nat → Prop}
open Lean.Grind PortChart ParityCode
open PortIndexBuild (Forest collapse)
open PortIndexBankCarry (body copy loop flush pass)
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {F P : Type}

open PortIndexBankPass (nodes)
inductive Stored (fr : Nat → Prop) (cutoff : Nat) (f ix : Nat → Nat) : Forest Nat Nat → Nat → Prop where
  | endOf {t i} : Safe fr cutoff f ix t (ix i) → Stored fr cutoff f ix (.endOf t) i
  | more {l item r i} :
    Safe fr cutoff f ix l (ix i) → ix (i+1)=item →
    100≤item → item<cutoff → ix item=f item+1 → fr item →
    Stored fr cutoff f ix r (i+2) → Stored fr cutoff f ix (.more l item r) i

theorem Stored.move {cutoff cutoff' pos : Nat} {f a b : Nat → Nat} {forest : Forest Nat Nat}
    (h : Stored fr cutoff f a forest pos) (more : cutoff≤cutoff')
    (arena : ∀ i, 100≤i → i<cutoff → b i=a i) (buf : ∀ i≥pos, b i=a i) :
    Stored fr cutoff' f b forest pos := by
  induction h with
  | @endOf t i r =>
    exact .endOf ((buf i (Nat.le_refl _)) ▸
      extend more (r.same arena))
  | @more l item r i a' label lo hi tag marked rs ih =>
    refine .more ((buf i (Nat.le_refl _)) ▸ extend more (a'.same arena))
      ((buf _ (by omega)).trans label) lo (by omega) ((arena _ lo hi).trans tag) marked
      (ih (fun i h => buf i (by omega)))

structure Outcome (fr : Nat → Prop) (x y : Ctrl F P) (cutoff : Nat) (f : Nat → Nat) (r : Forest Nat Nat) : Prop where
  array : Stored fr (cutoff+4*nodes r.size) f y.index (collapse f r) (x.index 81)
  ptr : y.index 60=cutoff+4*nodes r.size
  base : y.index 96=x.index 96
  nextCount : y.index 99=x.index 99
  zero : y.index 84=x.index 84
  keep : ∀ i, 100≤i → i<cutoff ∨ (cutoff+4*nodes r.size≤i ∧ i<x.index 81) → y.index i=x.index i
  val : y.value=x.value
  field : y.field=x.field
  result : y.result=x.result

structure Ready (fr : Nat → Prop) (x : Ctrl F P) (base cutoff : Nat) (f : Nat → Nat) (r : Forest Nat Nat) : Prop where
  arena : 100≤cutoff
  space : cutoff+4*r.size≤base
  alloc : x.index 60=cutoff
  source : x.index 80=base
  dest : x.index 81=base
  size : x.index 82=r.size
  scanBase : x.index 96=base
  trail : x.index 83=1
  zero : x.index 84=0
  data : Stored fr cutoff f x.index r base
  above : ∀ i, cutoff≤i → fr i

#print axioms Stored.move

end PortFence
