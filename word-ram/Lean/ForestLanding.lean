import ForestSearch
import RouteRestart

/-!
What remains at a second collision is to encode the actual compressed
forest as a valid general-search panel. The codec must keep the matrix,
the prices, and the visible senders and blocks. The general scanner's
outcome is a theorem, not part of the codec contract.
-/
namespace ForestLine.Executable
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ParityBud ParityGuard ParityExplore ParitySenderScan
variable {F P : Type} [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {e : Ticket F P} {p : Panel F (Lex P)}

def Ticket.block (u : Input F P) (e : Ticket F P) (x : Nat) : Option Nat :=
  if (select u e.z).group u x then none else some (x/2)

structure Landed (u : Input F P) (e : Ticket F P) (p : Panel F (Lex P)) : Prop where
  basis : p.B = e.t.B
  rest : p.N = e.t.N
  table : p.M = (select u e.z).table u e.t e.z
  signed : p.dual.h = e.b.state.a
  prices : p.dual.q = e.b.state.p
  heights : p.g.h = e.b.state.h
  send : ∀ i, p.g.role i = .plus ↔ i ∈ e.b.state.R
  blocks : ∀ i ∈ e.b.state.R, ∀ j ∈ e.b.state.R,
    p.g.block i = p.g.block j ↔ e.block u i = e.block u j

theorem Certified.distinct (cert : Certified u sc e) :
    e.block u e.b.i ≠ e.block u e.b.j := by
  obtain ⟨q,c,_,r⟩ := cert.post
  obtain ⟨d,b⟩ := r.hit.different
  unfold Ticket.block
  split <;> split
  · next hi hj => exact False.elim (b ⟨(c.group _).mp hi,(c.group _).mp hj⟩)
  · simp
  · simp
  · exact fun eq => d (Option.some.inj eq)

theorem Certified.strong (cert : Certified u sc e) (land : Landed u e p)
    (v : Valid u p) : Strong p.g e.b.i e.b.j ∧ p.graph.edge e.b.i e.b.j := by
  obtain ⟨q,c,_,r⟩ := cert.post
  have out : Outside p.g e.b.i e.b.j := fun eq =>
    cert.distinct ((land.blocks _ r.hit.live _ r.pair).mp eq)
  refine ⟨⟨out,(land.send _).mpr r.hit.live,(land.send _).mpr r.pair⟩,?_⟩
  have height : p.g.h e.b.i + p.g.h e.b.j = 0 := by rw [land.heights,r.hit.height]
  have table : p.M = q.table := land.table.trans c.table
  rcases r.hit.tight.1 with nz | nz
  · exact ParityExplore.tight v out (by rw [table]; exact nz) height
  have h := ParityExplore.tight v (Ne.symm out) (by rw [table]; exact nz)
    (by rw [AddCommMonoid.add_comm]; exact height)
  obtain ⟨e,h⟩ := (p.dual.edge _ _).mp h
  apply (p.dual.edge _ _).mpr
  refine ⟨e.symm,?_⟩
  rw [ParityTight.sep_symm,AddCommMonoid.add_comm,h]

theorem Certified.scanned (cert : Certified u sc e) (land : Landed u e p)
    (v : Valid u p) :
    meet p = some (e.b.i,e.b.j) ∨ meet p = some (e.b.j,e.b.i) := by
  obtain ⟨s,h⟩ := cert.strong land v
  cases f : meet p with
  | none => exact False.elim (((missed p.atlas p.dual (dis v) v.live).mp f) _ _ s h)
  | some a =>
    obtain ⟨i,j⟩ := a
    rcases (found p.atlas p.dual (dis v) f).2.2 _ _ s h with
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inl rfl
    · exact .inr rfl

#print axioms Certified.distinct
#print axioms Certified.strong
#print axioms Certified.scanned

end ForestLine.Executable
