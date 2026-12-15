import WordPriceCapital
namespace WordSize
open Lean.Grind ParityCode ParityPrice ParityGuard ParityProgressWitness ParityShieldPort
  PortChart.Exit ForestLine.Executable
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
set_option linter.unusedSectionVars false
variable {F P : Type} [IntModule P] [LE P] [DecidableLE P] [DecidableEq F] [Field F]
  {sc : Scalars P} {u : Input F P} {a : Desk F P} {s : Frontline F P}
  {w : Books P} {mark : Nat → Option Nat}
  {i j x y k d l B S M A H n : Nat} {δ : Lex P} {π : Axis (Lex P)}

open ParityBud
variable {w' : Books P}

structure Bank (π : Axis (Lex P)) (S M : Nat) (u : Input F P) (w : Books P) : Prop where
  real : ∀ i∈ends (graph u), π.Small M (w.p i)
  face : ∀ k∈w.cs, π.Small (M+S) (w.q k)

structure Reprice (u : Input F P) (w w' : Books P) : Prop where
  real : ∀ i∈ends (graph u), w'.p i=w.p i ∨ w'.p i= -w.p i
  face : ∀ k∈w'.cs, w'.q k=0 ∨ k∈w.cs ∧ w'.q k=w.q k

theorem Bank.carry (r : Reprice u w w') (h : Bank π S M u w) : Bank π S M u w' := by
  constructor
  · intro i m
    rcases r.real i m with same|neg
    · rw [same];exact h.real _ m
    rw [neg];exact (h.real _ m).neg
  intro k m
  rcases r.face k m with zero|⟨mem,same⟩
  · rw [zero];exact π.empty _
  rw [same];exact h.face _ mem

theorem sandwich (h : Station sc u s w) (g : Interior π S s.desk s.mark w) (m : k∈w.cs) :
    π.Small S (w.p (w.link k).1) ∨ π.Small S (w.p (w.link k).2) := by
  have v := h.escrow.toNetwork
  obtain ⟨d,mk⟩ := h.ports.cover k m
  have ax := v.axes m
  by_cases e : (w.link k).1=d
  · have ne := (v.own k m k m).mpr rfl
    exact .inr (g _ ax.2 d (by rw [←v.inner k m,mk]) (fun eq => ne (by rw [e,eq])))
  exact .inl (g _ ax.1 d mk e)

theorem inside (h : Station sc u s w) (g : Interior π S s.desk s.mark w) (m : k∈w.cs)
    (idle : ∀ i∈s.desk.shelf.axes, ∀ d, s.mark (s.desk.s.g.block i)=some d → i≠d → w'.p i=w.p i) :
    π.Small S (w'.p (w.link k).1) ∨ π.Small S (w'.p (w.link k).2) := by
  have v := h.escrow.toNetwork
  obtain ⟨d,mk⟩ := h.ports.cover k m
  have ax := v.axes m
  have hs (i) (mi : i∈s.desk.shelf.axes) (key : s.mark (s.desk.s.g.block i)=some d) (ne : i≠d) :
      π.Small S (w'.p i) := (idle i mi d key ne).symm ▸ (g i mi d key ne)
  by_cases e : (w.link k).1=d
  · have ne := (v.own k m k m).mpr rfl
    exact .inr (hs _ ax.2 (by rw [←v.inner k m,mk]) (fun eq => ne (by rw [e,eq])))
  exact .inl (hs _ ax.1 mk e)

theorem realAxis (h : Station sc u s w) {i} (m : i∈ends (graph u)) : i∈s.desk.shelf.axes :=
  h.escrow.layout.order.mem_iff.mpr (List.mem_append_left _ (h.armed.ready.table.part.subset m))

theorem deposit (h : Station sc u s w) (g : Interior π S s.desk s.mark w)
    (bound : ∀ i∈s.desk.shelf.axes, π.Small M (w'.p i))
    (same : w'.cs=w.cs)
    (idle : ∀ i∈s.desk.shelf.axes, ∀ d, s.mark (s.desk.s.g.block i)=some d → i≠d → w'.p i=w.p i)
    (due : ∀ k∈w.cs,w'.p (w.link k).1+w'.p (w.link k).2=w'.q k) :
    Bank π S M u w' := by
  refine ⟨fun _ m => bound _ (realAxis h m),?_⟩
  intro k m
  rw [same] at m
  rw [←due k m]
  obtain ⟨x,y⟩ := h.escrow.toNetwork.axes m
  rcases inside h g m idle with a|a
  · exact (a.add (bound _ y)).mono (by omega)
  exact (bound _ x).add a

theorem Capital.bank (h : Station sc u s w) (g : Interior π S s.desk s.mark w)
    (v : Capital π M s.desk s.mark w) (o : π.Small B s.desk.s.origin) :
    Bank π S (M+B) u w :=
  deposit h g (fun _ m => v.raw o m) rfl (by intros;rfl) h.escrow.due

theorem Capital.ticked (h : Station sc u s w) (g : Interior π S s.desk s.mark w)
    (v : Capital π M s.desk s.mark w) (o : π.Small B (s.desk.s.origin - δ)) :
    Bank π S (M+B) u (w.tick s.desk s.mark δ) := by
  apply deposit h g (fun _ m => (v.bump (δ:=δ)).raw o m) rfl
  · intro i _ d key dif
    simp only [Books.tick,velocity,key,ite_eq_right dif]
    grind
  intro k m
  simp only [Books.tick]
  rw [←h.escrow.due k m]
  grind only

theorem classify (h : Station sc u s w) (m : i∈s.desk.shelf.axes) :
    i∈ends (graph u) ∨ ∃ k∈w.cs,i=(w.link k).1 ∨ i=(w.link k).2 := by
  rcases List.mem_append.mp (h.escrow.layout.order.mem_iff.mp m) with real|ax
  · exact .inl (h.armed.ready.table.part.mem_iff.mpr real)
  right
  change i∈ends (w.cs.map w.link) at ax
  generalize w.cs=ks at ax ⊢
  induction ks with
  | nil => contradiction
  | cons k ks ih =>
    rw [List.map_cons,ends] at ax
    rcases List.mem_cons.mp ax with eq|other
    · exact ⟨k,List.mem_cons_self,.inl eq⟩
    rcases List.mem_cons.mp other with eq|rest
    · exact ⟨k,List.mem_cons_self,.inr eq⟩
    obtain ⟨r,mr,t⟩ := ih rest
    exact ⟨r,List.mem_cons_of_mem _ mr,t⟩

theorem Bank.read (h : Station sc u s w) (g : Interior π S s.desk s.mark w)
    (b : Bank π S M u w) (m : i∈s.desk.shelf.axes) : π.Small (M+S+S) (w.p i) := by
  rcases classify h m with real|⟨k,mk,eq⟩
  · exact (b.real _ real).mono (by omega)
  have q := b.face _ mk
  have due := h.escrow.due k mk
  rcases sandwich h g mk with a|a
  · rcases eq with e|e
    · rw [e];exact a.mono (by omega)
    rw [e,show w.p (w.link k).2=w.q k-w.p (w.link k).1 by grind only]
    exact q.sub a
  rcases eq with e|e
  · rw [e,show w.p (w.link k).1=w.q k-w.p (w.link k).2 by grind only]
    exact q.sub a
  rw [e];exact a.mono (by omega)

theorem Bank.withdraw (h : Station sc u s w) (g : Interior π S s.desk s.mark w)
    (b : Bank π S M u w) (o : π.Small B s.desk.s.origin) :
    Capital π (M+S+S+B) s.desk s.mark w := by
  intro i m
  have v := b.read h g m
  cases grade s.desk s.mark i
  · exact v.sub o
  · exact v.mono (by omega)
  exact v.add o

#print axioms Capital.ticked
#print axioms Bank.withdraw
end WordSize
