import BoardAfterWall
/-!
Suppressing silent idle labels only in the exposed constituents.
The sign desk, active book, real prices and physical chart are
unchanged. No support assumption is needed here.
-/
namespace ForestLine.Executable.Desk
open Lean.Grind ParityCode ParityGuard ParityPrice ForestChain BoardCalendar
  PortChart.Exit
variable {F P : Type} {a : Desk F P} {pool : Nat→Roster} {mark : Nat→Option Nat}
  {k d i : Nat}

def dim (a : Desk F P) (pool : Nat→Roster) : Desk F P :=
  {a with s := {a.s with g := {a.s.g with
    role := fun i => if a.s.g.role i=.idle ∧ ¬ (pool i).site i then .minus else a.s.g.role i}}}

theorem dimPlus : (a.dim pool).s.g.role i=.plus ↔ a.s.g.role i=.plus := by
  simp only [dim];split <;> grind only

theorem dimIdle : (a.dim pool).s.g.role i=.idle ↔ a.s.g.role i=.idle ∧ (pool i).site i := by
  simp only [dim];split <;> grind only

theorem dimVisible (v : a.s.g.role i≠.idle ∨ (pool i).site i) :
    (a.dim pool).s.g.role i=a.s.g.role i := by
  simp only [dim];split <;> grind only

theorem dimAt : (a.dim pool).s.At k i ↔ a.s.At k i :=
  and_congr_left' dimPlus

variable [IntModule P] [LE P] {sc : Scalars P}

theorem dimBack {n : Node Nat a.s.ls (a.s.Own k)}
    (h : a.s.Backward sc k d n) : (a.dim pool).s.Backward sc k d n :=
  ⟨h.parent,fun i=>dimAt.trans (h.names i),h.ports,h.stem,h.entry,h.price,h.normal⟩

theorem dimCatalogue (h : a.s.Catalogue sc) : (a.dim pool).s.Catalogue sc := by
  constructor
  · intro x sx
    rcases h.card _ (dimPlus.mp sx) with ⟨n,o⟩|⟨z,n,o⟩
    · refine .inl ⟨n,fun i=>(o.names i).trans dimAt.symm,o.ports,?_,o.normal⟩
      have same : (a.dim pool).s.input (a.s.prev (a.s.g.block x)) =
          a.s.input (a.s.prev (a.s.g.block x)) := by
        cases a.s.prev (a.s.g.block x) <;> rfl
      change n.Price sc a.s.g.h ((a.dim pool).s.input (a.s.prev (a.s.g.block x)))
      rw [same];exact o.price
    exact .inr ⟨z,n,dimBack o⟩
  intro x r sx pa
  obtain ⟨sr,dep,ng,tie⟩ := h.parent x r (dimPlus.mp sx) pa
  exact ⟨dimPlus.mpr sr,dep,fun y=>ng (dimPlus.mp y),tie⟩

variable [Field F]
theorem dimUnsealed (v : a.Unsealed sc) : (a.dim pool).Unsealed sc := by
  refine ⟨v.sparse,dimCatalogue v.book,fun _ _ h=>v.links _ _ (dimPlus.mp h),v.bound,?_,
    v.dual,?_,?_⟩
  · intro x y r z sx sy
    exact v.corner x y r z (dimPlus.mp sx) (dimPlus.mp sy)
  · intro i mi
    obtain ⟨x,sx,eq⟩ := v.active i mi
    exact ⟨x,dimPlus.mpr sx,eq⟩
  intro i mi idle x sx
  exact v.idle i mi (dimIdle.mp idle).1 x (dimPlus.mp sx)

theorem dimLive (v : a.LiveState sc) : (a.dim pool).LiveState sc := by
  have w := dimUnsealed (pool:=pool) v.unsealed
  refine ⟨w.sparse,w.book,w.links,w.bound,?_,w.dual,w.active,w.idle⟩
  intro x y r z sx sy
  exact v.protect x y r z (dimPlus.mp sx) (dimPlus.mp sy)

omit [Field F] in
theorem dimFacing (v : a.Facing sc mark) : (a.dim pool).Facing sc mark := by
  intro x r sx pa
  have old := v x r (dimPlus.mp sx) pa
  change (match mark (a.s.g.block x) with
    | none => (a.dim pool).Lone (a.s.g.block x)
    | some d => (a.dim pool).spareBud d ∧
      (a.s.entry x=d ∨ (d=x ∧ (a.dim pool).s.ReverseAt sc x)))
  cases eq : mark (a.s.g.block x) with
  | none => rw [eq] at old;exact old
  | some d =>
    rw [eq] at old
    refine ⟨old.1,old.2.imp_right ?_⟩
    rintro ⟨e,n,o⟩
    exact ⟨e,n,dimBack o⟩

theorem dimHistory {s : Log F P} : Adjust sc s (s.rebind (s.desk.dim pool)) :=
  .shade rfl rfl (fun _ _=>dimPlus) (fun _ _=>rfl)

#print axioms dimUnsealed
#print axioms dimLive
#print axioms dimFacing
#print axioms dimHistory
end ForestLine.Executable.Desk
