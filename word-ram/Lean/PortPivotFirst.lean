import PortPivotDefect

/-! Direct interface: exact collision, definite positive progress from the old unnormalized gate, chart feasibility and objective conservation. When m=2 the very first exchange already answers the input. -/
set_option linter.deprecated false

namespace PortPivot
open PortEvent
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P} {i j : Nat}

variable {a b r s : Nat} {d : Bid}
variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]


variable {t : Lex P}
open ParityTerminal

omit [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P] in
theorem cost_pairs (even : u.m%2=0) (p : Written sc u x (grand u)) (t : Lex P)
    {B : Pairs Nat} (h : B ⊆ ordinary u ++ units u) :
    (price (atPrice u x t) (ends B)).main = price (fullCost u sc) B := by
  induction B with
  | nil => rfl
  | cons e es ih =>
    have pairEq := conserved even p t e (h List.mem_cons_self)
    have sum := ih (fun _ hz => h (List.mem_cons_of_mem _ hz))
    have eq : (atPrice u x t e.1).main + (atPrice u x t e.2).main = fullCost u sc e :=
      congrArg Lex.main pairEq
    change (atPrice u x t e.1).main + ((atPrice u x t e.2).main +
      (price (atPrice u x t) (ends es)).main) = fullCost u sc e + price (fullCost u sc) es
    rw [sum,←eq]
    grind

omit [LT P] [Std.LawfulOrderLT P] in
theorem minimum_of_finished {q : ParityInit.Table Nat F} {B : Pairs Nat}
    (even : u.m%2=0) (p : Written sc u x (grand u))
    (v : ParityInit.Valid (normalized u) u.rows (ends (ordinary u ++ units u)) (atPrice u x t) q)
    (g : ∃ N, (ordinary u ++ units u).Perm (B++N)) (perm : q.B.Perm (ends B)) :
    Minimum (normalized u) u.rows (ordinary u ++ units u) (fullCost u sc) B := by
  refine ⟨g,⟨perm.length_eq.symm.trans v.basis.1,perm.nodup_iff.mp v.basis.2.1,?_⟩,?_⟩
  · exact ParityPeel.reorder v.basis.2.2 (List.Perm.refl _) perm
  · intro use alt
    obtain ⟨N,part⟩ := g
    have sub : B ⊆ ordinary u ++ units u := fun _ h => part.mem_iff.mpr (List.mem_append_left N h)
    have e := ParityInitBest.minimum v (ends_sub List.filter_sublist).subset alt
    rw [price_perm _ perm] at e
    rw [←cost_pairs even p t sub,←cost_pairs even p t List.filter_sublist.subset]
    exact e.1

theorem rank_two (win : Winner u x d) (p : Written sc u x (grand u)) (rank : u.m=2) :
    u.right (ParityPenalty.decode u.G (extra u) u.w (penalty u sc) [pair d.line]) := by
  have even : u.m%2=0 := by omega
  have mem : pair d.line ∈ ordinary u ++ units u := by
    apply List.mem_append_left
    change pair d.line ∈ ParityCollision.lines u
    rw [ParityPriceDigits.listed]
    exact List.mem_map.mpr ⟨_,List.mem_range.mpr win.offer.line,rfl⟩
  apply terminal sc even
  apply minimum_of_finished even p (phase2_valid win p even) ⟨_,List.perm_cons_erase mem⟩
  have n := residual_length win.offer
  have z : residual u d = [] := List.length_eq_zero_iff.mp (by omega)
  rw [target_B even win.offer,z]
  rcases order u d.line with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
  · exact List.Perm.swap _ _ _
  · exact List.Perm.refl _

def contact (u : Input F P) (x : Ctrl F P) (t : Lex P) : Prop :=
  ∃ j i, j < count u ∧ i < u.m ∧ W u j i ≠ 0 ∧ started u x t j ∧
    rootCost u x t i = trailCost u x t j

theorem contact_iff (win : Winner u x d) (p : Written sc u x (grand u)) (even : u.m%2=0)
    (ht : t ≤ clock sc u x d) : contact u x t ↔ t = clock sc u x d := by
  constructor
  · rintro ⟨j,i,hj,hi,nz,_,eq⟩
    exact ((trail_safe win p even hj hi ht nz).2 eq).1
  · intro e
    subst t
    have h := win.tight p
    exact ⟨_,_,win.offer.line,win.offer.col,win.offer.trail_live even,h.1,h.2.2⟩

theorem after_gate (win : Winner u x d) (start : Found sc u x) (even : u.m%2=0) :
    best x < clock sc u x d := by
  have b : Begin sc u {x with pc:=87} := start.input.beginState
  have w := win.offer
  have p : Written sc u x (grand u) := b.prices
  have c : cell u x d.top d.line := by
    have f : Fill u x.field u.m 0 := b.mem.data
    have := bounds even
    have := w.line
    refine ⟨w.row,w.line,?_⟩
    rw [hit,f.done w.row (by unfold span;omega),f.done w.row (by unfold span;omega)]
    exact w.top.live
  have c' : cell u {x with pc:=87} d.top d.line := c
  obtain ⟨r,s,h,e⟩ := hitPanel b even c'
  have h' : First u x (best x) := start.input.event.first
  have le : best x ≤ gap u x d.top d.line := by
    have eq : gap u x d.top d.line = stored x s - stored x r := e
    rw [eq]
    exact h'.2.2 r s h
  have lr := (win.strict p).1
  grind

structure Augmented (sc : Scalars P) (u : Input F P) (x : Ctrl F P) (d : Bid) : Prop where
  optimal : Winner u x d
  progress : 0 < clock sc u x d
  earliest : ∀ t ≤ clock sc u x d, contact u x t ↔ t = clock sc u x d
  feasible : ParityInit.Valid (normalized u) u.rows (ends (ordinary u ++ units u))
    (atPrice u x (clock sc u x d)) (phase2 u d)
  balances : ∀ e ∈ ordinary u ++ units u, atPrice u x (clock sc u x d) e.1 +
    atPrice u x (clock sc u x d) e.2 = tagged sc u e
  fewer : ParityDefect.defect (phase2 u d).B (ordinary u ++ units u) + 2 = u.m
  two : u.m=2 → u.right (ParityPenalty.decode u.G (extra u) u.w (penalty u sc) [pair d.line])

theorem augmentation (win : Winner u x d) (b : Begin sc u x) (even : u.m%2=0) :
    Augmented sc u x d :=
  ⟨win,win.interval b even,fun _ => contact_iff win b.prices even,phase2_valid win b.prices even,
    conserved even b.prices _,defect_exact even win.offer,rank_two win b.prices⟩

theorem first (b : Begin sc u x) (pos : 0 < u.m) (even : u.m%2=0) :
    ∃ d, choose u x = some d ∧ Augmented sc u x d := by
  obtain ⟨d,h,w⟩ := chosen b.prices pos even
  exact ⟨d,h,augmentation w b even⟩

theorem from_gate (start : Found sc u x) (pos : 0 < u.m) (even : u.m%2=0) :
    ∃ d, choose u x = some d ∧ best x < clock sc u x d ∧ Augmented sc u x d := by
  obtain ⟨d,h,w⟩ := first start.input.beginState pos even
  have o : Winner u x d := ⟨w.optimal.offer,w.optimal.least⟩
  exact ⟨d,h,after_gate o start even,
    ⟨o,w.progress,w.earliest,w.feasible,w.balances,w.fewer,w.two⟩⟩

end PortPivot

