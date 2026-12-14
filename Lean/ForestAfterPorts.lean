import ForestAfterDual
import ForestPricing

/-!
Descent into the *next* search without assuming its matching or
potential state. The old zero-price block of the just-completed
merger is now a genuine positive block. Its witness can be contracted
on any ambient list meeting it exactly in that witness. -/
namespace ForestFirstPorts
open Lean.Grind ForestLine ParityCode ParityGrowth ParityGrowthSolve
  ParityBR ParityBRUnique ParityPrice ParityBud ParityProgressWitness
  ParityPriceMotion ParityLayout

variable {F P : Type} {u : Input F P}
  [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  {w : Certificate u sc t z} {q : Post w}


variable {k r x y : Nat} {ls W D U : List Nat}
  {R : Nat → Prop} {L : List Nat} {δ : Lex P}
  (v : ParityPriceEvent.Valid u sc t) (m : Placed q k r ls) (pos : 0 < δ)

include m pos in
theorem switchMatch {p : Nat → Prop} (sub : ∀ i, p i → i ∈ route r ls) {n : Nat → Nat} :
    Match q.graph p n ↔ Match (q.after R L δ) p n := by
  constructor
  · intro M
    refine ⟨M.maps,M.inv,M.non,?_,?_⟩
    · intro i hi
      exact (q.innerSame (m.within (sub _ hi)) (m.within (sub _ (M.maps _ hi)))).mpr
        (M.edge i hi)
    intro c hc
    rcases (q.afterPos pos c).mp hc with h|e
    · exact M.tight _ h
    subst c
    exact fun i _ hi _ => False.elim (hi.2.2 (m.within (sub _ (M.maps i hi.1))))
  intro M
  refine ⟨M.maps,M.inv,M.non,?_,fun c hc => M.tight c ((q.afterPos pos _).mpr (.inl hc))⟩
  intro i hi
  exact (q.innerSame (m.within (sub _ hi)) (m.within (sub _ (M.maps _ hi)))).mp
    (M.edge i hi)

include m pos in
theorem newUnique :
    Unique (q.after R L δ) (holes (route r ls) k) := by
  obtain ⟨f,F,unique⟩ := m.port.child.unique
  have sw := fun f => switchMatch (R:=R) (L:=L) (n:=f) m pos
    (p:=holes (route r ls) k) (fun _ h => h.1)
  exact ⟨f,(sw f).mp F,fun g h => unique g ((sw g).mpr h)⟩

/-- No fictitious positive branch at time zero: this is the first use
of the newly paid cut. -/
def exactTrace (q : Post w) (W J : List Nat) :=
  ∀ i ∈ W, q.interior i → i ∈ J

include m pos in
theorem newPort (confined : exactTrace q W (route r ls)) :
    ParitySenderPair.Port (q.after R L δ) W (route r ls) k := by
  refine ⟨m.nd,m.port.odd,newUnique m pos,?_,?_⟩
  · intro c hc i hi ci j hj cj
    apply confined _ hj
    rcases (q.afterPos pos _).mp hc with ⟨a,ha,_,e⟩|e
    · subst c
      have eq : i/2 = a := of_decide_eq_true ci
      have eq' : j/2 = a := of_decide_eq_true cj
      have inner := m.reals hi (eq.symm ▸ ha)
      exact .inl (by rwa [eq',← eq])
    subst c; exact cj
  intro c hc ck
  rcases (q.afterPos pos _).mp hc with old|e
  · exact m.port.child.odd _ old ck
  subst c
  exact ⟨route r ls,m.nd,m.port.odd,fun i => ⟨fun hi => ⟨hi,m.within hi⟩,And.left⟩⟩

include v m pos in
theorem newPiece (ok : Prepared q)
    (confined : exactTrace q W (route r ls)) (sub : route r ls ⊆ W) (support : D ⊆ W)
    (on : ∀ i, holes (route r ls) k i → i ∈ D) (active : k ∈ D → q.node.live k) :
    ForestPortLift.Piece (q.after R L δ) W D (route r ls) k := by
  refine ⟨newPort m pos confined,sub,m.point,support,?_,on,?_⟩
  · exact .inr ⟨q.interior,(q.afterPos pos _).mpr (.inr rfl),
      fun _ hi => ⟨confined _ hi,fun h => m.within h⟩⟩
  intro hk i hi y hy out adj f F
  have old := (switchMatch m pos (p:=holes (route r ls) i) (fun _ h => h.1)).mpr F
  have cost := samePrice v m ok hi old
  have ey : ¬q.interior y := fun yy => out (confined _ (support hy) yy)
  exact injectContact v (active hk) (m.within hi) ey adj.1 cost

include v m pos in
theorem extendMatch (ok : Prepared q)
    (confined : exactTrace q W (route r ls)) (sub : route r ls ⊆ W) (support : D ⊆ W)
    (on : ∀ i, holes (route r ls) k i → i ∈ D) (active : k ∈ D → q.node.live k)
    (res : ForestPortLift.residual D (route r ls) k U)
    (small : Unique (q.after R L δ) (fun i => i ∈ U)) :
    Unique (q.after R L δ) (fun i => i ∈ D) :=
  ForestPortLift.liftOne (newPiece v m pos ok confined sub support on active) res small
theorem cancelSub {T : Type} [IntModule T] {a b d : T} (h : a - d = b - d) : a = b := by grind

include v in
theorem atContact (run : q.Reach R L) (hx : q.node.live x)
    (inY : q.interior y) (outZ : ¬q.interior k)
    (adj : Touch q.table y k)
    (eq : height q.area q.cs (q.nextSigned R L δ) (q.nextRate δ) y =
      height q.area q.cs (q.nextSigned R L δ) (q.nextRate δ) x) : y = x := by
  rw [q.newHeight run inY,q.newHeight run (.inl (candidateReal hx))] at eq
  exact injectContact v hx inY outZ adj (cancelSub eq)

/-- Every positive step on the formal ray leaves an actual BR4
certificate at every point, with an extra lifting theorem when the
point remains exposed. The same witnesses work for all step lengths. -/
structure NextBlock (q : Post w) (R : Nat → Prop) (L : List Nat) : Prop where
  injective : ∀ {k r x j ls rs}, Placed q k r ls → Placed q x j rs →
    q.node.live k → q.node.live x → r = j →
    (∀ a, a ∈ idsOf ls ↔ a ∈ idsOf rs) → k = x
  boundary : ∀ {x y}, q.interior x → ¬q.interior y → Touch q.table x y →
    q.node.live x ∨ (q.parent ≠ none ∧ x = tip u)
  distinguish : ∀ (δ : Lex P) {x y k}, q.node.live x → q.interior y → ¬q.interior k →
    Touch q.table y k →
    height q.area q.cs (q.nextSigned R L δ) (q.nextRate δ) y =
      height q.area q.cs (q.nextSigned R L δ) (q.nextRate δ) x → y = x
  routes : ∀ k, q.lines (k/2) → ∃ r ls, Placed q k r ls ∧
    ∀ δ : Lex P, 0 < δ →
      ParitySenderPair.Port (q.after R L δ) (route r ls) (route r ls) k ∧
      ∀ W D, exactTrace q W (route r ls) → route r ls ⊆ W → D ⊆ W →
        (∀ i, holes (route r ls) k i → i ∈ D) → (k ∈ D → q.node.live k) →
        ForestPortLift.Piece (q.after R L δ) W D (route r ls) k

include v in
theorem nextBlock {i j : Nat} {xs ys : List Nat} (h : Chosen w q i j x y xs ys)
    (run : q.Reach R L) : NextBlock q R L := by
  refine ⟨fun m n => routeInjective v m n h.ready,contactPort v,fun _ => atContact v run,?_⟩
  intro a ha
  obtain ⟨b,ls,M⟩ := placed v h ha
  exact ⟨b,ls,M,fun _ p =>
    ⟨newPort M p (fun _ hi _ => hi),fun _ _ => newPiece v M p h.ready⟩⟩

open ForestLine.Executable

theorem afterFirst (run : ParityEncounter.run u sc = .merge t z) :
    ∃ w : Certificate u sc t z, ∃ q : Post w, Readout (select u z) q ∧ q.Physical ∧
      NextBlock q (fun x => x ∈ q.result.1) q.result.2 := by
  have h := ParityEncounter.progress u sc
  rw [run] at h
  obtain ⟨w,q,r,p⟩ := computes run
  exact ⟨w,q,r,p,nextBlock h.1.1 r.chosen p.final.1⟩

#print axioms switchMatch
#print axioms newUnique
#print axioms newPort
#print axioms newPiece
#print axioms extendMatch
#print axioms cancelSub
#print axioms atContact
#print axioms nextBlock
#print axioms afterFirst
end ForestFirstPorts
