import ForestRoutes
import ForestMarket

/-!
Persistent matching dictionary of the first merged unit. Old
interior edges and the positive masks determine all local BR4
witnesses independently of the changes outside the unit.
The allowed-loss lemma for a live candidate uses the *actual*
positive mask at strictly positive elapsed time and no order
assumption on the other exposed sites.
-/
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



open ForestLine.Executable ParityBRChain ForestPortLift
variable {k r x y : Nat} {ls W D U : List Nat} {c : Choice} {s : Pulse P}
  (v : ParityPriceEvent.Valid u sc t) (h : Matches c q) (tgt : Placed q k r ls)
  (m : q.Market s) (pos : 0 < s.time)

include tgt m pos in
theorem changeMarket {p : Nat → Prop} (sub : ∀ i, p i → i ∈ route r ls) {n : Nat → Nat} :
    Match q.graph p n ↔ Match (q.marketGraph s) p n := by
  constructor
  · intro M
    refine ⟨M.maps,M.inv,M.non,?_,?_⟩
    · intro i hi
      exact (m.preserved (tgt.within (sub _ hi)) (tgt.within (sub _ (M.maps _ hi)))).mpr
        (M.edge i hi)
    intro c hc
    rcases (m.positiveCuts pos c).mp hc with h|e
    · exact M.tight _ h
    subst c
    exact fun i _ hi _ => False.elim (hi.2.2 (tgt.within (sub _ (M.maps i hi.1))))
  intro M
  refine ⟨M.maps,M.inv,M.non,?_,fun c hc => M.tight c ((m.positiveCuts pos _).mpr (.inl hc))⟩
  intro i hi
  exact (m.preserved (tgt.within (sub _ hi)) (tgt.within (sub _ (M.maps _ hi)))).mp
    (M.edge i hi)

include tgt m pos in
theorem uniqueMarket :
    Unique (q.marketGraph s) (holes (route r ls) k) := by
  obtain ⟨f,F,unique⟩ := tgt.port.child.unique
  have sw := fun f => changeMarket (n:=f) tgt m pos
    (p:=holes (route r ls) k) (fun _ h => h.1)
  exact ⟨f,(sw f).mp F,fun g h => unique g ((sw g).mpr h)⟩


include tgt m pos in
theorem persistentPort (confined : exactTrace q W (route r ls)) :
    ParitySenderPair.Port (q.marketGraph s) W (route r ls) k := by
  have B := newPort (R:=Post.send s) (L:=s.L) tgt pos confined
  have sn : ∀ f, (q.marketGraph s).pos f → (q.after (Post.send s) s.L s.time).pos f :=
    fun f a => (q.afterPos pos f).mpr ((m.positiveCuts pos f).mp a)
  exact ⟨B.nd,B.odd,uniqueMarket tgt m pos,fun _ a => B.child.localCut _ (sn _ a),
    fun _ a => B.child.odd _ (sn _ a)⟩

include v h m pos in
theorem marketPort (hk : q.lines (k/2))
    (confined : exactTrace q W (choiceRoute u c k)) :
    ParitySenderPair.Port (q.marketGraph s) W (choiceRoute u c k) k :=
  persistentPort (exactChoice v h hk) m pos confined

def exposed (q : Post w) (i : Nat) := q.node.live i ∨ (q.parent ≠ none ∧ i = tip u)

include v tgt m pos in
theorem onlyExposed (ok : Prepared q) (live : q.node.live k) :
    Only (q.marketGraph s) (route r ls) k (exposed q) := by
  intro E use allow n liveN
  obtain ⟨z,hz,del⟩ := pending liveN tgt.nd tgt.port.odd
  have one : ∀ i, E i ↔ i = z := by
    intro i
    constructor
    · intro a
      exact allow q.interior ((m.positiveCuts pos _).mpr (.inr rfl)) i z
        ⟨tgt.within (use _ a).1,a⟩ ⟨tgt.within hz,del⟩
    rintro rfl
    exact del
  have eq : stays (route r ls) E = holes (route r ls) z := by
    funext i
    exact propext (and_congr Iff.rfl (not_congr (one i)))
  rw [eq] at liveN
  have old := (changeMarket tgt m pos (p:=holes (route r ls) z) (fun _ g => g.1)).mpr liveN
  have price := samePrice v tgt ok hz old
  have zk : z = k := by
    rcases (use z del).2 with hz'|⟨np,e⟩
    · exact candHeight hz' live price
    subst z
    exact (tipHeightNe live np price.symm).elim
  exact zk ▸ one

include v h m pos in
theorem marketBlock (live : q.node.live k)
    (confined : exactTrace q W (choiceRoute u c k)) (sub : choiceRoute u c k ⊆ W) :
    Block (q.marketGraph s) W (choiceRoute u c k) k (exposed q) := by
  have tgt := exactChoice v h (candidateReal live)
  have port := persistentPort tgt m pos confined
  exact ⟨tgt.point,sub,port.child.localCut,port.child.odd,port.child.unique,
    onlyExposed v tgt m pos h.ready live⟩

include v h m pos in
theorem marketPiece (hk : q.lines (k/2))
    (confined : exactTrace q W (choiceRoute u c k)) (sub : choiceRoute u c k ⊆ W)
    (support : D ⊆ W) (on : ∀ i, holes (choiceRoute u c k) k i → i ∈ D)
    (active : k ∈ D → q.node.live k) :
    Piece (q.marketGraph s) W D (choiceRoute u c k) k := by
  have t := exactChoice v h hk
  refine ⟨marketPort v h m pos hk confined,sub,t.point,support,?_,on,?_⟩
  · exact .inr ⟨q.interior,(m.positiveCuts pos _).mpr (.inr rfl),
      fun _ hi => ⟨confined _ hi,fun a => t.within a⟩⟩
  intro kd i hi y hy out adj f F
  have ey : ¬q.interior y := fun yy => out (confined _ (support hy) yy)
  have ei := contactPort v (t.within hi) ey adj.1
  have A := marketBlock v h m pos (active kd) confined sub
  exact ((A.br5 (fun a => a = i) (by rintro _ rfl; exact ⟨hi,ei⟩)
    (fun _ _ _ _ a b => a.2.trans b.2.symm) f F) i).mp rfl

include v h m pos in
theorem marketExtend (hk : q.lines (k/2))
    (confined : exactTrace q W (choiceRoute u c k)) (sub : choiceRoute u c k ⊆ W)
    (support : D ⊆ W) (on : ∀ i, holes (choiceRoute u c k) k i → i ∈ D)
    (active : k ∈ D → q.node.live k)
    (res : residual D (choiceRoute u c k) k U)
    (small : Unique (q.marketGraph s) (fun i => i ∈ U)) :
    Unique (q.marketGraph s) (fun i => i ∈ D) :=
  liftOne (marketPiece v h m pos hk confined sub support on active) res small

include v h m pos in
theorem marketInjective (a : q.node.live k) (b : q.node.live x)
    (area : ∀ i, i ∈ choiceRoute u c k ↔ i ∈ choiceRoute u c x) : k = x := by
  have tgt := exactChoice v h (candidateReal a)
  have aux := exactChoice v h (candidateReal b)
  have p := persistentPort aux m pos (W:=choiceRoute u c x) (fun _ h _ => h)
  obtain ⟨f,F,_⟩ := p.child.unique
  have eq : holes (choiceRoute u c x) x = holes (choiceRoute u c k) x := by
    funext i
    exact propext (and_congr (area i).symm Iff.rfl)
  change Match _ (holes (choiceRoute u c x) x) _ at F
  rw [eq] at F
  exact (((onlyExposed v tgt m pos h.ready a) (fun i => i = x)
    (by rintro _ rfl; exact ⟨(area _).mpr aux.point,.inl b⟩)
    (fun _ _ _ _ a b => a.2.trans b.2.symm) f F x).mp rfl).symm

include m in
theorem marketDistinct (a : q.node.live k) (b : q.node.live x)
    (same : s.h k = s.h x) : k = x := by
  rw [m.interiorHeight (.inl (candidateReal a)),m.interiorHeight (.inl (candidateReal b))] at same
  exact candHeight a b (cancelSub same)

#print axioms changeMarket
#print axioms uniqueMarket
#print axioms persistentPort
#print axioms marketPort
#print axioms onlyExposed
#print axioms marketBlock
#print axioms marketPiece
#print axioms marketExtend
#print axioms marketInjective
#print axioms marketDistinct
end ForestFirstPorts
