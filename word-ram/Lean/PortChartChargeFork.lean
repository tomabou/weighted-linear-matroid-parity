import PortChartChargeClip
import ForestDeskFork

/-! Derive the new price and charge identities at the fork computed from the actual desk. Nothing in the proof assumes that the new support is flat. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {i j k l r t b : Nat}


namespace Exit
open ForestLine.Executable (Book Desk Fork Cutout)
open ParityProgressWitness (height)
variable {a : Desk F P} {S : Nat → Nat → Bool} {cs buds : List Nat} {q p : Nat → Lex P}
    {c : Cutout} {ds : Pairs Nat} {v : ParityUnits.Units a.s.g Nat}

structure Local (a : Desk F P) (S : Nat → Nat → Bool) (cs : List Nat) : Prop where
  scope : ∀ k∈cs,∀ i,S k i=true → i∈a.shelf.axes
  block : ∀ k∈cs,∀ i j,S k i=true → S k j=true → a.s.g.block i=a.s.g.block j

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem Local.uniform (z : Local a S cs) (fresh : a.shelf.Fresh (a.tag c t b)) :
    ∀ k∈cs,∀ i j,S k i=true→S k j=true→(a.tag c t b).inside i=(a.tag c t b).inside j := by
  intro k m i j hi hj
  apply Bool.eq_iff_iff.mpr
  unfold Desk.tag
  rw [ForestLine.Executable.Shelf.inside fresh (z.scope k m i hi),
    ForestLine.Executable.Shelf.inside fresh (z.scope k m j hj),z.block k m i j hi hj]

omit [DecidableEq F] [DecidableLE P] in
theorem Local.persist (z : Local a S cs) (fresh : a.shelf.Fresh (a.tag c t b)) :
    Local (a.clip c t b) S cs := by
  refine ⟨fun k m i hi => ForestLine.Executable.Shelf.axisRead.mpr (.inl (z.scope k m i hi)),?_⟩
  intro k m i j hi hj
  change (a.s.fold c t b).g.block i=(a.s.fold c t b).g.block j
  rw [(Book.oldAxis fresh (z.scope k m i hi)).2,(Book.oldAxis fresh (z.scope k m j hj)).2]
  simp only [ForestLine.Executable.Cutout.fuse,z.block k m i j hi hj]

omit [DecidableEq F] [DecidableLE P] in
theorem stemPrice (state : a.LiveState sc) (dual : a.Ledger S q cs p buds)
    (prev : v.prev=a.s.prev) (fork : Fork v i j c)
    (fresh : a.shelf.Fresh (a.tag c t b)) (stem : (a.tag c t b).stem=some r) :
    let e := a.tag c t b
    e.inside r=false ∧ e.inside e.gate=true ∧
      height S cs p q r+a.s.g.h e.gate=0 ∧ a.s.g.h e.gate=height S cs p q e.gate := by
  have st : a.s.before c=some r := stem
  obtain ⟨out,inn,eq⟩ := Book.opening state.book prev fork st
  obtain ⟨pr,_,hit⟩ := state.oldStem prev fork st
  have fromParent := (state.book.parent _ _ fork.root.1 pr).1
  have toGate := (state.book.entrance fork.root.1 pr).1
  have sides := ForestLine.Executable.Shelf.places state.sparse hit
  refine ⟨Bool.eq_false_iff.mpr (mt (ForestLine.Executable.Shelf.inside fresh sides.1).mp out),
    (ForestLine.Executable.Shelf.inside fresh sides.2).mpr inn,?_,dual.prices _ toGate⟩
  rw [←dual.prices _ (state.book.candidate fromParent)]
  exact eq

omit [DecidableEq F] [DecidableLE P] in
theorem priceRead (state : a.LiveState sc) (dual : a.Ledger S q cs p buds)
    (locality : Local a S cs)
    (plan : a.s.Plan c t b) (fresh : a.shelf.Fresh (a.tag c t b)) :
    ∀ x, (a.clip c t b).s.candidate x=true → (a.clip c t b).s.g.h x =
      height S cs (install p a.s.g.h (a.tag c t b)) q x := by
  intro x on
  change (a.s.fold c t b).g.h x = _
  by_cases key : x=b
  · subst x
    have ne : b≠t := plan.free.2.2.symm
    rw [vacantPrice locality.scope (show b ∉ a.shelf.axes from fresh.2.1)]
    simp only [Book.fold,install,Desk.tag,ForestLine.Executable.Cutout.clip,Book.mouth,ite_eq_right ne,↓reduceIte]
  have old : a.s.candidate x=true := ((plan.named key).mp on).elim And.left And.left
  rw [plan.oldHeight old,dual.prices _ old,ParityProgressWitness.height,ParityProgressWitness.height,
    oldPrice fresh (state.bound _ old)]

variable [Std.IsLinearOrder P] [OrderedAdd P]

theorem folded (g : a.shelf.Grounded (normalized u) u.rows (ends (graph u))) (layout : a.shelf.Layout ds)
    (pay : Charges sc u a.shelf.B a.shelf.N a.shelf.D a.shelf.E S q cs p)
    (state : a.LiveState sc) (dual : a.Ledger S q cs p buds)
    (locality : Local a S cs)
    (prev : v.prev=a.s.prev) (dep : v.depth=a.s.depth) (fork : Fork v i j c)
    (fresh : a.shelf.Fresh (a.tag c t b)) :
    let z := a.clip c t b
    let p' := install p a.s.g.h (a.tag c t b)
    Local z S cs ∧ z.Ledger S q cs p' (b::buds) ∧
      Charges sc u z.shelf.B z.shelf.N z.shelf.D z.shelf.E S q cs p' := by
  have res := clip g layout pay dual.nonneg dual.dual fresh locality.scope
    (locality.uniform fresh) (fun _ st=>stemPrice state dual prev fork fresh st)
  have plan := state.book.plan prev dep fork (state.free fresh)
  refine ⟨locality.persist fresh,⟨res.nn,?_,priceRead state dual locality plan fresh,res.bound⟩,
    res.charges⟩
  intro x m k mk
  rcases List.mem_cons.mp m with rfl|h
  · exact Bool.eq_false_iff.mpr (fun on=>fresh.2.1 (locality.scope k mk _ on))
  exact dual.bare _ h k mk

#print axioms folded
end Exit
end PortChart
