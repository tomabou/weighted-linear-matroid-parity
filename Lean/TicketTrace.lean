import TicketLedger

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! A trace certificate after reclassifying the dummy pair.  Agreement
of cut predicates is required only on the original panel. Unused names
may therefore be allocated to new gates. The proof concerns every
collision with the specified projections, in either pivot orientation. -/
namespace TicketTrace
open Lean.Grind ParityCode ParityPrice ParityGrowthSolve ParityPricePlain
  ParityPriceMotion ParityBud ParityCollision ParityDefect ImmReady ImmBuild
  ParityInvariantCuts ParityInvariantPort ParityInvariant ParityExplore
  ParityConnectGate ParityPeelPass
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P]
    [DecidableEq P] [DecidableLE P] [LT P] [Std.IsLinearOrder P]
    [Std.LawfulOrderLT P] [OrderedAdd P] {u : Input F P} {sc : Scalars P}
    {B' : List Nat}

structure Aligned (w : Packet.Ticket u sc) (z : Collision u w.p.B B' (Lex P)) : Prop where
  rest : z.N = w.p.N
  rows : z.D++z.U = w.p.D++w.p.U
  cols : z.E++z.W = w.p.E++w.p.W
  table : z.M = w.p.M
  price : z.dual.h = w.p.dual.h
  cuts : z.dual.cs = w.p.dual.cs
  same : ∀ k ∈ w.p.dual.cs, ∀ i ∈ axis w.p, z.dual.S k i = w.p.dual.S k i

variable {w : Packet.Ticket u sc} {z : Collision u w.p.B B' (Lex P)} (a : Aligned w z)

theorem real (w : Packet.Ticket u sc) : ends (lines u) ⊆ axis w.p := by
  intro i hi
  have := w.hit.valid.part.mem_iff.mp hi
  simp only [axis,X,Y,List.mem_append] at this ⊢
  grind

theorem slots (w : Packet.Ticket u sc) :
    w.p.D++w.p.U = [row u w.t (ImmData.parent w.z)] ∧
    w.p.E++w.p.W = [col u w.t (ImmData.parent w.z)] := by
  rw [w.hit.rowSlot,w.hit.colSlot,w.hit.pending.1,w.hit.pending.2]
  exact ⟨rfl,rfl⟩

theorem tip (w : Packet.Ticket u sc) :
    T u ∈ (w.p.D++w.p.U) ++ (w.p.E++w.p.W) := by
  rw [(slots w).1,(slots w).2,row,col]
  split <;> simp

include a

theorem gate {k : Nat} (hk : k ∈ z.old) :
    (z.gate k).row = row u w.t (ImmData.parent w.z) ∧
    (z.gate k).col = col u w.t (ImmData.parent w.z) ∧
    k = ImmData.gate w.z / 2 := by
  have x : (z.gate k).row ∈ z.D := by
    rw [←z.slots.rows]
    exact List.mem_map_of_mem (List.mem_map_of_mem hk)
  have y : (z.gate k).col ∈ z.E := by
    rw [←z.slots.cols]
    exact List.mem_map_of_mem (List.mem_map_of_mem hk)
  have rx := (a.rows.trans (slots w).1)
  have cy := (a.cols.trans (slots w).2)
  have hx := List.mem_append_left z.U x
  have hy := List.mem_append_left z.W y
  rw [rx,List.mem_singleton] at hx
  rw [cy,List.mem_singleton] at hy
  refine ⟨hx,hy,?_⟩
  have p := z.slots.ports k (List.mem_append_left _ hk)
  have kc := a.cuts ▸ p.mem
  have ne := (splitKey p p.mem).mpr rfl
  have r : (z.gate k).row ∈ axis w.p :=
    List.mem_append_left _ (List.mem_append_right _ (a.rows ▸ List.mem_append_left z.U x))
  have c : (z.gate k).col ∈ axis w.p :=
    List.mem_append_right _ (List.mem_append_right _ (a.cols ▸ List.mem_append_left z.W y))
  rw [a.same k kc _ r,a.same k kc _ c,w.hit.members,hx,hy] at ne
  rw [w.hit.cuts] at kc
  exact (ImmStatic.dummy u (ready u sc w.h.1 w.h.2.2.2 w.m)
    k kc _ List.mem_cons_self).mp ne

theorem shape : Shape z := by
  refine ⟨a.cuts.symm ▸ TicketLedger.nd w,?_,?_⟩
  · intro k hk
    rw [a.cuts] at hk
    exact .change (TicketLedger.cut w k hk) (fun i hi => a.same k hk i (real w hi))
  intro k hk _
  rw [a.cuts] at hk
  by_cases e : k = ImmData.gate w.z / 2
  · by_cases old : k ∈ z.old
    · exact .inl old
    have nil : z.old = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro j hj
      exact old (((gate a hj).2.2.trans e.symm) ▸ hj)
    have d := z.slots.rows.symm
    have c := z.slots.cols.symm
    rw [nil] at d c
    have mt := tip w
    have mem : T u ∈ axis w.p := by
      simp only [axis,X,Y,List.mem_append] at mt ⊢
      grind
    right
    left
    refine ⟨T u,?_,?_⟩
    · rw [←a.rows,←a.cols,d,c] at mt
      exact mt
    rw [a.same _ hk _ mem,w.hit.members,e]
    simp [ImmDual.sets,ImmDual.inside]
  · obtain ⟨l,hl,single,inside⟩ := TicketLedger.source w k hk e
    refine .inr (.inr ⟨l,hl,single,?_⟩)
    rw [a.same _ hk _ (real w (ParityTight.ends_iff.mpr ⟨l,hl,.inl rfl⟩))]
    exact inside

theorem face {k : Nat} (hk : k ∈ z.old) :
    (z.gate k).tipRow = true ↔ ImmData.parent w.z ∈ w.t.B := by
  have p := z.slots.ports k (List.mem_append_left _ hk)
  have kc := a.cuts ▸ p.mem
  have r : (z.gate k).row ∈ axis w.p := by
    rw [(gate a hk).1]
    unfold axis X
    rw [(slots w).1]
    simp
  rw [←(side p).1,a.same k kc _ r,w.hit.members,(gate a hk).1,row]
  rw [w.hit.cuts] at kc
  split
  next m =>
    rw [ImmStatic.tip u (ready u sc w.h.1 w.h.2.2.2 w.m) k kc]
    exact iff_of_true (gate a hk).2.2 m
  next m =>
    rw [ImmStatic.bare u (ready u sc w.h.1 w.h.2.2.2 w.m) _ List.mem_cons_self k kc]
    exact iff_of_false Bool.false_ne_true m

theorem insideReal {k i : Nat} (hk : k ∈ z.old) (hi : i ∈ ends (lines u))
    (mem : inside (z.gate k) i) :
    i = ImmData.gate w.z ∨ i = ImmData.child w.z := by
  have p := z.slots.ports k (List.mem_append_left _ hk)
  have h := (p.same i).mp mem
  rw [a.same k (a.cuts ▸ p.mem) i (real w hi),w.hit.members,(gate a hk).2.2] at h
  have ne : i ≠ T u := fun e => ImmReady.fresh u _ (.inl e) hi
  simpa [ImmDual.sets,ImmDual.inside,ne] using h

theorem noContact {k : Nat} (hk : k ∈ z.old) (i : Nat) (e : exposed z k i) : False := by
  have inner := (within e).1
  have data := (ready u sc w.h.1 w.h.2.2.2 w.m).data
  have disj := ImmBuild.dis u sc w.h.1
  rcases e with ⟨tr,x,r,_⟩ | ⟨tc,y,c,_⟩
  · rcases List.mem_append.mp x with x|x
    · rw [w.hit.basis] at x
      have hi := w.h.1.part.mem_iff.mpr (List.mem_append_left _ x)
      have orient := (face a hk).mp tr
      rcases data.matrix with ⟨_,g,b,_⟩|⟨q,_⟩
      · rcases insideReal a hk hi inner with h|h
        · exact disj i x (h.symm ▸ g)
        exact disj i x (h.symm ▸ b)
      exact disj _ orient q
    · rw [a.rows,(slots w).1,List.mem_singleton] at x
      exact r.2 (x.trans (gate a hk).1.symm)
  · rcases List.mem_append.mp y with y|y
    · rw [a.rest,w.hit.rest] at y
      have hi := w.h.1.part.mem_iff.mpr (List.mem_append_right _ y)
      rcases data.matrix with ⟨q,_⟩|⟨_,g,b,_⟩
      · exact Bool.false_ne_true (tc.symm.trans ((face a hk).mpr q))
      rcases insideReal a hk hi inner with h|h
      · exact disj i (h.symm ▸ g) y
      exact disj i (h.symm ▸ b) y
    · rw [a.cols,(slots w).2,List.mem_singleton] at y
      exact c.2 (y.trans (gate a hk).2.1.symm)

omit a in
def emptyPiece (ls : List Nat) : ParityUnits.Piece Nat ls where
  h := fun _ => 0
  area := fun _ => False
  stem := 0
  ports := fun _ => False
  proof := {
    dig := fun _ _ => 0
    free := id
    size := fun _ h => h.elim
    nonzero := fun _ h => h.elim
    support := fun _ h => h.elim
    sum := fun _ h => h.elim
    unique := fun _ _ h => h.elim
  }
  forward := true
  gate := 0

theorem chart {k : Nat} (hk : k ∈ z.old) : Nonempty (Chart z k) :=
  ⟨⟨fun _ => 0, fun _ _ _ => rfl, emptyPiece _,
    noContact a hk, fun i h => (noContact a hk i h).elim⟩⟩

theorem trace : Trace u sc (drop P) z := by
  refine ⟨?_, shape a, fun _ hk => chart a hk⟩
  rw [a.price,a.rest,a.table]
  exact TicketLedger.ledger w

#print axioms real
#print axioms slots
#print axioms tip
#print axioms gate
#print axioms shape
#print axioms face
#print axioms insideReal
#print axioms noContact
#print axioms chart
#print axioms trace
end TicketTrace
