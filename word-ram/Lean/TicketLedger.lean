import Packet

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Price conservation for the immediate branch. Insert the actual
tip and bud by a zero-charge normal pivot over the entire old basis
and complement. Keep the full enlarged axes through the measured
update. This works for either orientation of the new pair. -/
namespace TicketLedger
open Lean.Grind ParityCode ParityPrice ParityGrowthSolve ParityPricePlain
  ParityPriceMotion ParityBud ParityCollision ParityDefect ImmReady ImmBuild
  ParityProgressEdit ParityProgressRun ParityInvariantPrice
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P]
    [DecidableEq P] [DecidableLE P] [LT P] [Std.IsLinearOrder P]
    [Std.LawfulOrderLT P] [OrderedAdd P] {u : Input F P} {sc : Scalars P}

theorem insert {t : ParityInit.Table Nat F} {z : Result P} {r g a : Nat}
    (b : Ready u t z r g a) (v : ParityPriceEvent.Valid u sc t) (c : Certificate u sc t z) :
    Ledger u sc (drop P) t.B t.N (table u t r g a)
      (ImmDual.height (physical u t z.h z.time) (T u) (D u) g) := by
  let A := ImmDual.height (physical u t z.h z.time) (T u) (D u) g
  let cs := cuts u t
  let M : Board Nat Nat F (Lex P) :=
    ⟨t.B,t.N,[],cs,t.M,A,ImmDual.prices (fun _ => z.time) g⟩
  let pairOf := fun _ : Nat => (row u t r,col u t r)
  let C := ImmDual.sets S (T u) g a
  have info := ImmBuild.info u b sc v
  have displayed : Ledger u sc (drop P) t.B t.N M.M M.a :=
    .display c.ledger (.refl _) (.refl _) (fun _ m => ImmDual.real info _ m)
  have newR : row u t r ∉ t.B++t.N := by
    unfold row
    split
    · exact info.newT
    exact info.newD
  have newC : col u t r ∉ t.B++t.N := by
    unfold col
    split
    · exact info.newD
    exact info.newT
  have p : Pivot C pairOf M (g/2) (table u t r g a) := by
    refine ⟨fun m => newR (List.mem_append_left _ m),fun m => newC (List.mem_append_right _ m),
      ?_,?_,?_,?_,?_⟩
    · intro k hk
      change C k (row u t r) = C k (col u t r)
      dsimp only [C]
      rw [ImmSpeed.old u b k hk]
      unfold row col
      split <;> rw [b.off k hk (T u) (by simp),b.off k hk (D u) (by simp)]
    · simp [M,ImmDual.prices]
    · have ne : D u ≠ T u := by unfold D T; omega
      change A (row u t r) + A (col u t r) = 0
      unfold row col
      split <;> simp [A,ImmDual.height,ne] <;> grind
    · change table u t r g a (row u t r) (col u t r) ≠ 0
      unfold table row col
      split <;> exact ImmMatrix.pivot _ _ _ _ _ _
    · intro i _ j _
      change schur (table u t r g a) (row u t r) (col u t r) i j = t.M i j
      rw [(ImmBuild.rep u b sc v).2.2]
  have event : Event (lines u) t.B C pairOf g M
      (bordered pairOf M (g/2) (table u t r g a)) none := .makeNormal p
  exact .edit displayed (.next event (.empty _))

variable (w : Packet.Ticket u sc)

theorem ledger :
    Ledger u sc (drop P) w.p.B w.p.N w.p.M w.p.dual.h := by
  let b := ready u sc w.h.1 w.h.2.2.2 w.m
  obtain ⟨_,_,_,_,_,_,fire,m,h,_⟩ := w.checked
  rw [w.hit.vert,w.hit.basis,w.hit.rest,w.hit.updated,m,h]
  exact .edit (insert b w.h.1 w.h.2.2.2)
    (fire.edits (ImmData.gate w.z) (w.t.B++[row u w.t (ImmData.parent w.z)])
      (w.t.N++[col u w.t (ImmData.parent w.z)]))

theorem nd : w.p.dual.cs.Nodup := by
  let b := ready u sc w.h.1 w.h.2.2.2 w.m
  rw [w.hit.cuts]
  exact List.nodup_cons.mpr ⟨(ImmBuild.info u b sc w.h.1).fresh,nodup u w.t⟩

theorem cut (k : Nat) (_hk : k ∈ w.p.dual.cs) :
    ParityInvariantCuts.Cut u (w.p.dual.S k) := by
  let b := ready u sc w.h.1 w.h.2.2.2 w.m
  rw [w.hit.members]
  exact .change (.real k) (ImmStatic.incidence u b k)

theorem source (k : Nat) (hk : k ∈ w.p.dual.cs) (ne : k ≠ ImmData.gate w.z / 2) :
    ∃ e ∈ lines u, single w.p.B e = true ∧ w.p.dual.S k e.1 = true := by
  rw [w.hit.cuts] at hk
  obtain ⟨limit,split⟩ := enabled u w.t k ((List.mem_cons.mp hk).resolve_left ne)
  rw [w.hit.members,w.hit.basis]
  refine ⟨pair k,?_,split,?_⟩
  · rw [ParityPriceDigits.listed]
    exact List.mem_map.mpr ⟨k,List.mem_range.mpr limit,rfl⟩
  simp only [ImmDual.sets,if_neg ne,S,pair,decide_eq_true_eq]
  omega

#print axioms insert
#print axioms ledger
#print axioms nd
#print axioms cut
#print axioms source
end TicketLedger
