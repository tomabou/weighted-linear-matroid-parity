import ParityGrowth
import ParitySenderCuts
import ParityConnectPad

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
/-! The immediate contraction of one real pair. Both routes are kept.
Only a is eligible, and the incoming piece is the singleton bud d. -/
namespace ImmPath
open ParityBR ParityBRChain ParityBRUnique ParitySenderPair ParitySenderCuts
  ParityBud ParityGuard ParityUnits

variable {G : Graph Nat} {t d g a r x y : Nat}

def route (t g a x : Nat) := if x = a then [t,g,a] else [t,a,g]
def part (d t g a x : Nat) : ParityPD.Part Nat := ⟨d,[d],d,t,route t g a x,x⟩

theorem triple (nd : [t,g,a].Nodup) (tg : G.edge t g) (gt : G.edge g t)
    (off : ∀ c, G.pos c → ∀ i ∈ [t,g,a], ¬ c i) :
    Port G [t,g,a] [t,g,a] a := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  refine ⟨by simp [nd.1.1,nd.1.2,nd.2.1],by simp,?_,fun _ _ _ _ _ _ m _ => m,?_⟩
  · apply retype _ (ParityConnectPad.pair tg gt nd.1.1)
    intro i
    simp [holes]
    grind
  · exact fun c hc h => (off c hc _ (by simp) h).elim

theorem bud (off : ∀ c, G.pos c → ∀ i ∈ [t,g,a], ¬ c i) :
    Port G [d,t,g,a] [d] d ∧ OneCut G [d,t,g,a] [d] := by
  have b := singleton G [d,t,g,a] d (fun _ => True) List.mem_cons_self
    (fun c hc _ i hi ci => (List.mem_cons.mp hi).resolve_right (fun e => off c hc _ e ci))
  exact ⟨⟨by simp,rfl,b.br4,b.isolated,b.odd⟩,
    .inl (fun _ _ l r => (List.mem_singleton.mp l).trans (List.mem_singleton.mp r).symm)⟩

structure Paths (G : Graph Nat) (t d g a : Nat) : Prop where
  nd : [d,t,g,a].Nodup
  out : Port G [t,g,a] [t,g,a] a
  hidden : Port G [t,a,g] [t,a,g] g
  ins : Port G [d,t,g,a] [d] d ∧ OneCut G [d,t,g,a] [d]
  br5 : Only G [t,g,a] a (fun i => i = a)
  marks : ∀ s, G.pos (fun i => s i = true) → Odd s [t,g,a] ∧ Odd s [t,a,g]
  inputs : ∀ s : Nat → Bool, Odd s [d]
  block : Block G [d,t,g,a] [t,g,a] a (fun i => i = a)

theorem certify (nd : [d,t,g,a].Nodup) (tg : G.edge t g) (gt : G.edge g t)
    (ta : G.edge t a) (atip : G.edge a t)
    (off : ∀ c, G.pos c → ∀ i ∈ [t,g,a], ¬ c i) : Paths G t d g a := by
  have n := (List.nodup_cons.mp nd).2
  have p := triple n tg gt off
  have q := triple ((List.Perm.swap _ _ _).cons t |>.nodup_iff.mp n) ta atip
    (fun c hc i hi => off c hc i ((List.Perm.swap _ _ _).cons t |>.mem_iff.mp hi))
  have big : Port G [d,t,g,a] [t,g,a] a :=
    ⟨n,by simp,p.child.unique,fun c hc i hi ci => (off c hc i hi ci).elim,p.child.odd⟩
  have b := ParitySenderPair.block big (fun _ m => List.mem_cons_of_mem _ m) (by simp)
  refine ⟨nd,p,q,bud off,b.br5,?_,?_,b⟩
  · intro s hs
    have zero := (ParityTight.zero s (xs:=[t,g,a])).mpr (off _ hs)
    have zero' := (ParityTight.zero s (xs:=[t,a,g])).mpr
      (fun i hi => off _ hs i ((List.Perm.swap _ _ _).cons t |>.mem_iff.mp hi))
    exact ⟨fun k => (k zero).elim,fun k => (k zero').elim⟩
  · intro s
    simp only [Odd,pop]
    cases s d <;> decide

theorem routes (p : Paths G t d g a) (hx : x = g ∨ x = a) :
    let J := route t g a x
    J.head? = some t ∧ J.getLast? = some x ∧ x ∈ J ∧ J.Perm [t,g,a] ∧
      Port G J J x ∧ d ∉ J ∧ ∀ s, G.pos (fun i => s i = true) → Odd s J := by
  have unique := (List.nodup_cons.mp p.nd).1
  have ga := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp p.nd).2).2).1
  rcases hx with rfl|rfl
  · rw [route,if_neg (show x ≠ a from fun e => ga (by simp [e]))]
    have eq : [t,a,x].Perm [t,x,a] := (List.Perm.swap _ _ _).cons _
    exact ⟨rfl,rfl,by simp,eq,p.hidden,fun h => unique (eq.mem_iff.mp h),
      fun s hs => (p.marks s hs).2⟩
  rw [route,if_pos rfl]
  exact ⟨rfl,rfl,by simp,.refl _,p.out,unique,fun s hs => (p.marks s hs).1⟩

/-- Real-endpoint part of BR2, uniformly in the order in which the
two ends were listed and in the side on which the new tip lies. -/
theorem full (p : Paths G t d g a) (pair : g/2 = a/2)
    (hx : x = g ∨ x = a) (k : Nat)
    (tfree : t/2 ≠ k) (dfree : d/2 ≠ k) :
    2*k ∈ [d] ++ route t g a x ↔ 2*k+1 ∈ [d] ++ route t g a x := by
  have e := (routes p hx).2.2.2.1
  have l := e.mem_iff (a:=2*k)
  have h := e.mem_iff (a:=2*k+1)
  have z := p.nd
  simp only [List.nodup_cons,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    not_or] at l h z ⊢
  rw [l,h]
  omega

theorem real {F P : Type} {u : ParityCode.Input F P} (p : Paths G t d g a)
    (pair : g/2 = a/2) (hx : x = g ∨ x = a)
    (tfree : t ∉ ends (ParityCollision.lines u)) (dfree : d ∉ ends (ParityCollision.lines u))
    (e : Nat × Nat) (he : e ∈ ParityCollision.lines u) :
    e.1 ∈ [d] ++ route t g a x ↔ e.2 ∈ [d] ++ route t g a x := by
  rw [ParityGrowth.padded] at he
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp he
  exact full p pair hx k (fun eq => tfree ((ParityGrowth.live_iff u t).mpr (eq ▸ hk)))
    (fun eq => dfree ((ParityGrowth.live_iff u d).mpr (eq ▸ hk)))

/-- At creation no older normal child lies below this singleton.
Its BR3 obligation is empty even if zero-priced unrelated units exist. -/
theorem untouched {K : Type} {old : List K} {inside : K → Nat → Prop}
    (p : Paths G t d g a) (hx : x = g ∨ x = a)
    (no : ∀ k ∈ old, ¬inside k t ∧ ¬inside k g ∧ ¬inside k a) :
    ∀ k ∈ old, ∀ j ∈ route t g a x, ¬inside k j := by
  intro k hk j hj
  have e := (routes p hx).2.2.2.1.mem_iff.mp hj
  have := no k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at e
  grind only

/-- PD0--PD4 for both new labels, at the same post-contraction frame.
A rank exclusion is required only for a genuine older eligible neighbor
of the new unit. -/
theorem link {f : ParityPD.Frame Nat} (p : Paths G t d g a) (hx : x = g ∨ x = a)
    (edge : ∀ i j, f.edge i j ↔ G.edge i j)
    (source : f.label r) (target : f.label x) (late : f.rank r < f.rank x)
    (one : f.input [d]) (three : f.output (route t g a x)) (dummy : f.pair d t)
    (head : ¬f.before [d] d) (rd : G.edge r d)
    (newer : ∀ i, f.label i → f.rank i < f.rank r → i ∉ [d,t,g,a])
    (old : ∀ i, f.label i → f.rank i < f.rank r → ¬G.edge i a ∧ ¬G.edge i d)
    (outside : r ∉ [d,t,g,a])
    (sealed : ∀ i, i ∉ [d,t,g,a] → ¬G.edge i t ∧ ¬G.edge i g)
    (cleared : ¬G.edge r a) :
    ParityPD.Link f r (part d t g a x) := by
  obtain ⟨first,last,_,perm,_⟩ := routes p hx
  refine ⟨source,target,late,rfl,rfl,first,last,one,three,(edge _ _).mpr rd,dummy,?_,?_,?_⟩
  · intro z lab lt j hj
    have h := (perm.cons d).mem_iff.mp hj
    have := old z lab lt
    have := sealed z (newer _ lab lt)
    rw [edge]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    grind only
  · intro j hj
    have h := perm.mem_iff.mp hj
    have := sealed r outside
    rw [edge]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    grind only
  · intro j hj before
    obtain rfl := List.mem_singleton.mp hj
    exact (head before).elim

#print axioms triple
#print axioms bud
#print axioms certify
#print axioms routes
#print axioms full
#print axioms real
#print axioms untouched
#print axioms link
end ImmPath
