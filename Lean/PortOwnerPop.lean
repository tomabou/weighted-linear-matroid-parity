import PortOwnerEdit
/-! Each signed release pops a single row, including the former exterior stalk coordinate. Every nonselected cut keeps its disclosure cells. -/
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

open Machine (nextRow nextCrown)

omit [Field F] [DecidableEq F] in
theorem find_erase (p : Nat→Bool) (neg : p k=false) (xs : List Nat) :
    (xs.erase k).find? p=xs.find? p := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    by_cases eq : i=k
    · subst i
      simp [List.find?,neg]
    simp [List.erase_cons_tail (show ¬(i==k)=true by simp [eq]),List.find?,ih]

theorem noTip (h : Shell u g w) (top : Top w k) (nd : w.cs.Nodup) :
    headKey (forgetKey w k) (bud w k)=none := by
  apply List.find?_eq_none.mpr
  intro j m
  obtain ⟨ne,mj⟩:=nd.mem_erase_iff.mp m
  change cabin w j (bud w k) ≠ true
  intro hit
  rcases cabin_iff.mp hit with own|same
  · exact Bool.false_ne_true ((h.outside top mj).symm.trans own)
  exact ne (h.budUnique mj top.1 same.symm)

theorem popped (p : Reveal w k i j) (h : Shell u g w) (post : Shell u g₁ (forgetKey w k))
    (top : Top w k) (nd : w.cs.Nodup) :
    nextCrown false (w.sets k i).toNat j (code ((headKey w i).map (bud w))) (1+i) (1+bud w k)=
      code ((headKey (forgetKey w k) i).map (bud w)) := by
  cases eq : w.sets k i with
  | true =>
    simpa [nextCrown] using p.exact h post nd top eq
  | false =>
    by_cases e : i=bud w k
    · subst i
      have z : j=0 := by
        by_cases y : j=0
        · exact y
        obtain ⟨l,t,c⟩:=p.origin y
        exact False.elim (Bool.false_ne_true (eq.symm.trans (h.inside t.key top.1 t.ne t.below c)))
      simp [nextCrown,noTip h top nd,z,code]
    have stop : cabin w k i=false := by simp [cabin,e,eq]
    have same : headKey (forgetKey w k) i=headKey w i := find_erase (fun t=>cabin w t i) stop w.cs
    simp [nextCrown,same,e]

theorem Cached.pop [IntModule P] [LE P] (p : Cached x N R V w)
    (a : Edit x y false N V w k) (h : Shell u g w) (post : Shell u g₁ (forgetKey w k))
    (top : Top w k) (nd : w.cs.Nodup)
    (lo : 49≤index R N) (gap : index R N+2≤V) (hi : ∀j∈w.cs,(w.link j).1<N) :
    Cached y N R V (forgetKey w k) := by
  refine ⟨⟨a.base p.toBase lo gap (hi _ top.1),?_⟩,(a.door lo gap).trans p.door,?_⟩
  · intro j m i r
    obtain ⟨ne,mj⟩:=nd.mem_erase_iff.mp m
    change Reveal _ _ _ (y.index (layer V N (w.link j).1+i))
    rw [a.earlier h top.1 mj ne (by omega) (hi _ mj) r]
    exact (p.childPreserved nd top).cells j m i r
  intro i r
  rw [a.current _ r,p.tips i r]
  exact popped (p.cells k top.1 i r) h post top nd

#print axioms Cached.pop

end PortOwnerView

