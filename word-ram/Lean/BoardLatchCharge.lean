import BoardMounted
/-!
Specialization of the fold laws for the determinant corner.
The stronger exclusion of all gate contacts is not presumed.
-/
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
omit [DecidableEq F] [DecidableLE P] in
theorem looseStemPrice (state : a.Unsealed sc) (dual : a.Ledger S q cs p buds)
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
theorem loosePriceRead (state : a.Unsealed sc) (dual : a.Ledger S q cs p buds)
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

theorem looseCharge (g : a.shelf.Grounded (normalized u) u.rows (ends (graph u))) (layout : a.shelf.Layout ds)
    (pay : Charges sc u a.shelf.B a.shelf.N a.shelf.D a.shelf.E S q cs p)
    (state : a.Unsealed sc) (dual : a.Ledger S q cs p buds)
    (locality : Local a S cs)
    (prev : v.prev=a.s.prev) (dep : v.depth=a.s.depth) (fork : Fork v i j c)
    (fresh : a.shelf.Fresh (a.tag c t b)) :
    let z := a.clip c t b
    let p' := install p a.s.g.h (a.tag c t b)
    Local z S cs ∧ z.Ledger S q cs p' (b::buds) ∧
      Charges sc u z.shelf.B z.shelf.N z.shelf.D z.shelf.E S q cs p' := by
  have res := clip g layout pay dual.nonneg dual.dual fresh locality.scope
    (locality.uniform fresh) (fun _ st=>looseStemPrice state dual prev fork fresh st)
  have plan := state.book.plan prev dep fork (state.free fresh)
  refine ⟨locality.persist fresh,⟨res.nn,?_,loosePriceRead state dual locality plan fresh,res.bound⟩,
    res.charges⟩
  intro x m k mk
  rcases List.mem_cons.mp m with rfl|h
  · exact Bool.eq_false_iff.mpr (fun on=>fresh.2.1 (locality.scope k mk _ on))
  exact dual.bare _ h k mk

#print axioms looseCharge
end Exit
end PortChart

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

open ForestLine.Executable.Desk (Response)
variable {w : Books P} {p : Nat → Lex P}
namespace Escrow
variable (h : Escrow sc u a mark w) (fresh : a.shelf.Fresh (a.tag c t b))
variable [Std.IsLinearOrder P] [OrderedAdd P] {v : ParityUnits.Units a.s.g Nat}

include h fresh in
theorem latched (g : a.shelf.Grounded (normalized u) u.rows (ends (graph u)))
    (state : a.Unsealed sc) (prev : v.prev=a.s.prev) (dep : v.depth=a.s.depth)
    (fork : Fork v i j c) :
    Escrow sc u (a.clip c t b) (Response.fuse.next a c b mark) (w.folder a c t b) := by
  obtain ⟨_,dual,pay⟩ := looseCharge g h.layout (h.paid g) state h.ledger h.loc prev dep fork fresh
  unfold Books.folder
  dsimp only
  cases stem : a.s.before c with
  | none =>
    exact ⟨h.toNetwork.source g fresh stem _,pay.pairs,fun _ m=>h.retain fresh m,
      forgetMarks dual,fun _ m e=>h.keptIdle fresh m e⟩
  | some r =>
    have free : Desk.spare w.cs∉w.cs := fun m=>Nat.lt_irrefl _ (Desk.spareGt m)
    refine ⟨h.toNetwork.child g fresh stem free _,pay.pairs,h.dueChild fresh free r,
      forgetMarks (widenLedger dual free (area a c t)),?_⟩
    intro x m idle
    exact (h.keptIdle fresh m idle).trans
      (newMetrics (q:=w.q) (p:=posted w a c t b) (S:=w.sets) free (area a c t) x x).2.symm

#print axioms latched
end Escrow
end Exit
end PortChart
