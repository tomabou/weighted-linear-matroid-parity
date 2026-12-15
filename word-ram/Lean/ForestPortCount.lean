import ParityBR
import ForestHeights

/-!
A cardinality proof of the port-level matching assertion for both AP3
and BR4.  The incidence graph among receiving ports is unrestricted.
All matches, including competing matches, are the supplied ParityBR.Match,
not lists of edges chosen by the algorithm.
-/
namespace ForestPortCount
open ParityBR
variable {V : Type} {G : Graph V} {P Q : List V} {m n : V → V}

def live (P Q : List V) (x : V) := x ∈ P ∨ x ∈ Q

def simple (G : Graph V) (P : List V) : Prop :=
  ∀ u ∈ P, ∀ v ∈ P, ∀ x ∈ P, ∀ y ∈ P, G.edge u v → G.edge x y →
      (u = x ∧ v = y) ∨ (u = y ∧ v = x)

def noPair (G : Graph V) (P : List V) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, ¬G.edge x y

def inlet (G : Graph V) (P Q : List V) : Prop :=
  ∀ r ∈ Q, ∀ x ∈ P, ∀ y ∈ P, G.edge x r → G.edge y r → x = y

def shape (G : Graph V) (P Q : List V) : Prop :=
  (P.length = Q.length ∧ noPair G P) ∨
  (P.length = Q.length + 2 ∧ simple G P)

theorem count (p : P.Nodup) (q : Q.Nodup)
    (fwd : ∀ x ∈ P, m x ∈ Q)
    (inj : ∀ x ∈ P, ∀ y ∈ P, m x = m y → x = y) :
    P.length ≤ Q.length := by
  classical
  induction P generalizing Q with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, rest⟩ := List.nodup_cons.mp p
    have mx := fwd x List.mem_cons_self
    have le : xs.length ≤ (Q.erase (m x)).length := by
      apply ih rest (q.erase _)
      · intro y hy
        apply q.mem_erase_iff.mpr
        have mem := List.mem_cons_of_mem x hy
        exact ⟨fun eq => hx ((inj y mem x List.mem_cons_self eq) ▸ hy), fwd y mem⟩
      · intro y hy z hz
        exact inj y (List.mem_cons_of_mem x hy) z (List.mem_cons_of_mem x hz)
    rw [List.length_erase_of_mem mx] at le
    have pos := List.length_pos_of_mem mx
    rw [List.length_cons]
    omega

theorem allIn {R : List V} (p : R.Nodup) (q : Q.Nodup)
    (M : Match G (live P Q) m)
    (inc : R ⊆ P) (equal : R.length = Q.length)
    (fwd : ∀ x ∈ R, m x ∈ Q) : ∀ r ∈ Q, m r ∈ P := by
  classical
  intro r hr
  apply Classical.byContradiction
  intro bad
  have le : R.length ≤ (Q.erase r).length := by
    apply count (m := m) p (q.erase r)
    · intro x hx
      apply q.mem_erase_iff.mpr
      exact ⟨fun eq => bad (by rw [←eq,M.inv _ (.inl (inc hx))]; exact inc hx), fwd x hx⟩
    · intro x hx y hy eq
      exact (M.inv x (.inl (inc hx))).symm.trans ((congrArg m eq).trans (M.inv y (.inl (inc hy))))
  rw [List.length_erase_of_mem hr] at le
  have pos := List.length_pos_of_mem hr
  omega

theorem pairExists (p : P.Nodup) (q : Q.Nodup)
    (M : Match G (live P Q) m) (surplus : Q.length < P.length) :
    ∃ x ∈ P, m x ∈ P := by
  apply Classical.byContradiction
  intro no
  have le : P.length ≤ Q.length := by
    apply count (m := m) p q
    · intro x hx
      exact (M.maps x (.inl hx)).resolve_left (fun h => no ⟨x,hx,h⟩)
    · intro x hx y hy eq
      exact (M.inv x (.inl hx)).symm.trans ((congrArg m eq).trans (M.inv y (.inl hy)))
  omega

/-- The only information about sender-sender edges is their absence in the
balanced case, or uniqueness up to orientation in the surplus-two case. -/
theorem receivers (p : P.Nodup) (q : Q.Nodup)
    (M : Match G (live P Q) m) (h : shape G P Q) :
    ∀ r ∈ Q, m r ∈ P := by
  classical
  rcases h with ⟨equal,no⟩|⟨more,only⟩
  · apply allIn p q M (fun _ h => h) equal
    intro x hx
    exact (M.maps x (.inl hx)).resolve_left (fun hy => no x hx _ hy (M.edge x (.inl hx)))
  obtain ⟨x,hx,mx⟩ := pairExists p q M (by omega)
  have hm : m x ∈ P.erase x := p.mem_erase_iff.mpr ⟨(M.non x (.inl hx)).symm,mx⟩
  let R := (P.erase x).erase (m x)
  have info : ∀ y ∈ R, y ≠ m x ∧ y ≠ x ∧ y ∈ P := by
    intro y hy
    obtain ⟨a,b⟩ := (p.erase x).mem_erase_iff.mp hy
    exact ⟨a,p.mem_erase_iff.mp b⟩
  have equal : R.length = Q.length := by
    unfold R
    rw [List.length_erase_of_mem hm,List.length_erase_of_mem hx]
    omega
  apply allIn ((p.erase x).erase (m x)) q M (fun _ hy => (info _ hy).2.2) equal
  intro y hy
  obtain ⟨a,b,c⟩ := info y hy
  apply (M.maps y (.inl c)).resolve_left
  intro my
  rcases only y c _ my x hx _ mx (M.edge y (.inl c)) (M.edge x (.inl hx)) with e|e
  · exact b e.1
  · exact a e.1

theorem forcedPair (p : P.Nodup) (q : Q.Nodup)
    (M : Match G (live P Q) m) (h : P.length = Q.length + 2)
    (only : simple G P) {a b : V} (ha : a ∈ P) (hb : b ∈ P)
    (hit : G.edge a b) : m a = b ∧ m b = a := by
  obtain ⟨x,hx,mx⟩ := pairExists p q M (by omega)
  rcases only a ha b hb x hx _ mx hit (M.edge x (.inl hx)) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨rfl,M.inv _ (.inl hx)⟩
  · exact ⟨M.inv _ (.inl hx),rfl⟩

theorem agree (p : P.Nodup) (q : Q.Nodup)
    (h : shape G P Q) (one : inlet G P Q)
    (M : Match G (live P Q) m) (N : Match G (live P Q) n) :
    ∀ x, live P Q x → n x = m x := by
  have atRecv : ∀ r ∈ Q, n r = m r := by
    intro r hr
    apply one r hr _ (receivers p q N h r hr) _ (receivers p q M h r hr)
    · have e := N.edge _ (N.maps r (.inr hr))
      rwa [N.inv r (.inr hr)] at e
    · have e := M.edge _ (M.maps r (.inr hr))
      rwa [M.inv r (.inr hr)] at e
  intro x hx
  rcases hx with hx|hx
  · rcases (M.maps x (.inl hx)) with mx|mx
    · rcases h with ⟨_,no⟩|⟨more,only⟩
      · exact False.elim (no x hx _ mx (M.edge x (.inl hx)))
      · exact (forcedPair p q N more only hx mx (M.edge x (.inl hx))).1
    · have e := (atRecv _ mx).trans (M.inv x (.inl hx))
      exact (congrArg n e.symm).trans (N.inv _ (.inr mx))
  · exact atRecv _ hx

theorem unique (p : P.Nodup) (q : Q.Nodup)
    (h : shape G P Q) (one : inlet G P Q)
    (M : Match G (live P Q) m) : Unique G (live P Q) :=
  ⟨m,M,fun _ N => agree p q h one M N⟩

/-!
Instantiating the counting lemma with the actual forest-digit theorem.
The cast from external ports to sending axes can rename a new tip to
the parent it copies, with injectivity required only among used senders.
-/
open Lean.Grind ParityCode ParityPrice
variable {W K D R : Type} [IntModule R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedAdd R] {sc : Scalars R}
  {price : W → Lex R} {forest : ForestSidon.Model W K D}
  (h : ForestDigits.Data sc forest.digit price) {f : V → W} {t : V → Lex R}
  {zero : Lex R}

structure Incidence (G : Graph V) (P Q : List V)
    (u : ForestSidon.Model W K D) (a : W → Lex R) (f : V → W)
    (t : V → Lex R) (zero : Lex R) : Prop where
  inj : ∀ x ∈ P, ∀ y ∈ P, f x = f y → x = y
  cross : ∀ x ∈ P, ∀ y ∈ P, G.edge x y → u.unit (f x) ≠ u.unit (f y)
  sum : ∀ x ∈ P, ∀ y ∈ P, G.edge x y → a (f x) + a (f y) = zero
  receive : ∀ x ∈ P, ∀ y ∈ Q, G.edge x y → a (f x) + t y = zero

variable (g : Incidence G P Q forest price f t zero)
include h g

theorem fromInlets : inlet G P Q := by
  intro r hr x hx y hy ex ey
  exact g.inj x hx y hy (ForestHeights.inlet_unique forest h
    (g.receive x hx r hr ex) (g.receive y hy r hr ey))

theorem fromSidon : simple G P := by
  intro u hu v hv x hx y hy uv xy
  rcases ForestHeights.tight_unique forest h
      (g.cross u hu v hv uv) (g.cross x hx y hy xy)
      (g.sum u hu v hv uv) (g.sum x hx y hy xy) with ab|ab
  · exact .inl ⟨g.inj _ hu _ hx ab.1,g.inj _ hv _ hy ab.2⟩
  · exact .inr ⟨g.inj _ hu _ hy ab.1,g.inj _ hv _ hx ab.2⟩

theorem missing {a b : W} (units : forest.unit a ≠ forest.unit b)
    (collision : price a + price b = zero) (out : ∀ x ∈ P, f x ≠ a) :
    noPair G P := by
  intro x hx y hy xy
  rcases ForestHeights.tight_unique forest h units (g.cross x hx y hy xy)
      collision (g.sum x hx y hy xy) with e|e
  · exact out x hx e.1.symm
  · exact out y hy e.1.symm

theorem forward {a b : W} (units : forest.unit a ≠ forest.unit b)
    (collision : price a + price b = zero) (out : ∀ x ∈ P, f x ≠ a)
    (p : P.Nodup) (q : Q.Nodup) (len : P.length = Q.length)
    (M : Match G (live P Q) m) : Unique G (live P Q) :=
  unique p q (.inl ⟨len,missing h g units collision out⟩) (fromInlets h g) M

theorem reverse (p : P.Nodup) (q : Q.Nodup) (len : P.length = Q.length+2)
    (M : Match G (live P Q) m) : Unique G (live P Q) :=
  unique p q (.inr ⟨len,fromSidon h g⟩) (fromInlets h g) M

#print axioms count
#print axioms allIn
#print axioms pairExists
#print axioms receivers
#print axioms forcedPair
#print axioms agree
#print axioms unique
#print axioms fromInlets
#print axioms fromSidon
#print axioms missing
#print axioms forward
#print axioms reverse
end ForestPortCount
