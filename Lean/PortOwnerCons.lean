import PortOwnerStack
/-! A laminar book may be extended at its head without any rebuilding, despite reusing an earlier logical key. Only currently retained links and masks are read. -/
namespace PortOwnerView
open Lean.Grind ParityCode ParityPrice ParityMachine
open ForestLine.Executable (Book Desk Frontline Shelf)
open PortChart.Exit (Books Network)
open PortBill (physical)
open TensorBlocks (Table)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {R N k i j l : Nat}
  {a d a₁ d₁ : Desk F P} {ms ds ms₁ ds₁ : Nat→Option Nat} {x y : Ctrl F P}
  {w v : Books P}


open PortChart.Exit (Ports Plain Station graph Topology)
open PortChart.Exit.Reopen (Shell bud tip headKey block marker cabin cabin_iff Top)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open PortChart.Exit.Station (forgetKey)
open ParityConnectGate (Below Laminar)
variable {V C p : Nat} {g g₁ : Shelf F} {s : Frontline F P}
variable [Field F] [DecidableEq F]

variable {xs : List Nat} {q : Nat}

omit [Field F] [DecidableEq F] in
theorem Reveal.unique (a : Reveal w k i p) (b : Reveal w k i q) : p=q := by
  by_cases h : p=0
  · by_cases z : q=0
    · exact h.trans z.symm
    obtain ⟨t,m,o⟩:=b.origin z
    exact (a.hit _ m o).trans (b.hit _ m o).symm
  obtain ⟨t,m,o⟩:=a.origin h
  exact (a.hit _ m o).trans (b.hit _ m o).symm

structure Cons (w v : Books P) (k : Nat) : Prop where
  order : v.cs=k::w.cs
  old : ∀i∈w.cs,v.link i=w.link i ∧ v.sets i=w.sets i

omit [Field F] [DecidableEq F] in
theorem Cons.bud (p : Cons w v k) (m : j∈w.cs) :
    PortChart.Exit.Reopen.bud v j=PortChart.Exit.Reopen.bud w j := by
  simp only [PortChart.Exit.Reopen.bud,(p.old _ m).1,(p.old _ m).2]

omit [Field F] [DecidableEq F] in
theorem Cons.crown (p : Cons w v k) (sub : xs⊆w.cs) (i : Nat) :
    PortOwnerView.crown v xs i=PortOwnerView.crown w xs i := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    have m:=sub List.mem_cons_self
    have c : cabin v j i=cabin w j i := by
      rw [cabin,cabin,p.bud m,(p.old _ m).2]
    have a:=ih (fun l h=>sub (List.mem_cons_of_mem _ h))
    unfold PortOwnerView.crown first at a ⊢
    cases h : cabin w j i <;> simp [List.find?,c,h,p.bud m,a]

theorem Cached.stack (b : Cached x N R V w) (h : Shell u g w) : Stack x N R V w w.cs := by
  refine ⟨b.toBase,b.door,b.tips,?_⟩
  intro ys j zs eq i m
  exact (b.cells j (by rw [eq];simp) _ m).unique (reveal h eq i)

omit [Field F] [DecidableEq F] in
theorem Stack.cons (b : Stack x N R V w w.cs) (p : Cons w v k) : Stack x N R V v w.cs := by
  refine ⟨b.toBase,b.door,?_,?_⟩
  · intro i m
    rw [b.tips i m,p.crown (fun _ r=>r)]
  intro ys j zs eq i m
  have mj : j∈w.cs:=by rw [eq];simp
  have sub : zs⊆w.cs:=by rw [eq];intro l a;simp [a]
  rw [(p.old _ mj).1,b.rowsAt _ _ _ eq i m,seen,seen,(p.old _ mj).2,p.crown sub]

#print axioms Stack.cons
#print axioms Cached.stack

end PortOwnerView

