import BoardPorts
/-!
After projecting to two ports per child, construct the actual alternating
list in both directions. The endpoint from the tip's matching edge is
read directly. Each included child key occurs once, and every transition
uses an old matched edge between *different* keys.
-/
namespace BoardWalk
open ParityBR
namespace Tiles

def Across (a : Tiles) (x y : Nat) :=
  a.key y = a.key x ∧ a.key x ∈ a.units ∧
    ((x = a.base (a.key x) ∧ y = a.port (a.key x)) ∨
     (x = a.port (a.key x) ∧ y = a.base (a.key x)))

def Join (a : Tiles) (G : Graph Nat) (x y : Nat) :=
  x ∈ a.cells ∧ y ∈ a.cells ∧ x ≠ a.g ∧ y ≠ a.g ∧ x ≠ a.t ∧ y ≠ a.t ∧
  a.mate x = y ∧ a.mate y = x ∧ a.key x ≠ a.key y ∧ G.edge x y ∧ G.edge y x

def run (a : Tiles) := walk a.pair a.mate a.t a.units.length a.g

variable {a : Tiles} {G : Graph Nat} {k i j x y z w : Nat} {xs : Legs}

theorem Across.swap (v : a.Across i j) : a.Across j i := by
  obtain ⟨s,m,h⟩ := v
  unfold Across
  rw [s]
  exact ⟨rfl,m,h.elim (fun r => .inr ⟨r.2,r.1⟩) (fun r => .inl ⟨r.2,r.1⟩)⟩

theorem Join.swap (v : a.Join G i j) : a.Join G j i := by
  obtain ⟨u,v,p,q,r,s,e,f,g,h,l⟩ := v
  exact ⟨v,u,q,p,s,r,f,e,g.symm,l,h⟩

theorem aligned (h : Route a.Across (a.Join G) x y xs) :
    keys a.key (Route.flipped xs) = (keys a.key xs).reverse := by
  induction h with
  | one e => simp [Route.flipped,keys,e.1]
  | @step i j z w tail e _ _ ih =>
    simp only [keys,Route.flipped,List.reverse_cons,List.map_append,List.map_cons,
      List.map_nil,Prod.swap_prod_mk,e.1] at *
    rw [ih]

namespace Layout
variable (h : a.Layout G)
include h

theorem valid (mi : i ∈ a.ports) (it : i ≠ a.t) :
    a.Across i (a.pair i) := by
  obtain ⟨ci,vi⟩ := listed.mp mi
  have k := h.covered _ ci it
  rw [pair]
  split
  next b => exact ⟨(h.portKey k).2.2.1,k,.inl ⟨b,rfl⟩⟩
  next b => exact ⟨(h.anchor _ k).2.2,k,.inr ⟨(vi.resolve_left it).resolve_left b,rfl⟩⟩

theorem pairFacts (v : a.Across i j) :
    i ∈ a.ports ∧ i ≠ a.t ∧ i ≠ j ∧ a.pair i = j := by
  obtain ⟨same,k,cases⟩ := v
  obtain ⟨mp,pt,kp,pb⟩ := h.portKey k
  obtain ⟨mb,bt,kb⟩ := h.anchor _ k
  rcases cases with ⟨ib,jp⟩|⟨ip,jb⟩
  · refine ⟨listed.mpr ⟨ib.symm ▸ mb,.inr (.inl ib)⟩,?_,?_,?_⟩
    · exact fun e => bt (ib.symm.trans e)
    · exact fun e => pb (jp.symm.trans (e.symm.trans ib))
    simp only [pair,ite_eq_left ib,jp]
  refine ⟨listed.mpr ⟨ip.symm ▸ mp,.inr (.inr ip)⟩,?_,?_,?_⟩
  · exact fun e => pt (ip.symm.trans e)
  · exact fun e => pb (ip.symm.trans (e.trans jb))
  have ne : i ≠ a.base (a.key i) := fun e => pb (ip.symm.trans e)
  simp only [pair,ite_eq_right ne,jb]

theorem deck : Deck a.ports a.key a.pair a.mate a.g a.t := by
  have g : a.Visible a.g := by
    by_cases b : a.g = a.base (a.key a.g)
    · exact .inr (.inl b)
    exact h.eligible h.gate h.apart b (.inl rfl)
  refine ⟨List.filter_sublist.nodup h.nd,listed.mpr ⟨h.gate,g⟩,
    listed.mpr ⟨h.tip,.inl rfl⟩,h.apart,?_,?_,?_⟩
  · intro i mi it
    have v := h.valid mi it
    obtain ⟨mj,jt,_,eq⟩ := h.pairFacts v.swap
    exact ⟨mj,jt,(h.pairFacts v).2.2.1,eq,v.1⟩
  · intro i mi it j mj jt k
    have v := (h.valid mi it).2.2
    have w := ((listed.mp mj).2.resolve_left jt)
    rw [k] at w
    grind only
  intro i mi gi
  have p : stays a.cells (· = a.g) i := ⟨(listed.mp mi).1,gi⟩
  exact ⟨h.closed mi gi,(h.matching.maps i p).2,h.matching.non i p,h.matching.inv i p⟩

theorem size : a.ports.length ≤ 2*a.units.length + 1 := by
  have sub : a.ports ⊆ a.t :: (a.units.map a.base ++ a.units.map a.port) := by
    intro i m
    obtain ⟨ci,vi⟩ := listed.mp m
    by_cases e : i = a.t
    · exact List.mem_cons.mpr (.inl e)
    have k := h.covered _ ci e
    apply List.mem_cons_of_mem
    apply List.mem_append.mpr
    exact (vi.resolve_left e).elim
      (fun t => .inl (List.mem_map.mpr ⟨_,k,t.symm⟩))
      (fun t => .inr (List.mem_map.mpr ⟨_,k,t.symm⟩))
  have bound := ParityForecast.distinct_cost h.deck.nd sub
  rw [List.length_cons,List.length_append,List.length_map,List.length_map] at bound
  omega

theorem follow (p : Route (Pass a.ports a.pair a.t) (Next a.mate) x y xs)
    (nd : (keys a.key xs).Nodup)
    (guard : x = a.g ∨ a.key a.g ∉ keys a.key xs) : Route a.Across (a.Join G) x y xs := by
  induction p with
  | one v => rw [v.2.2]; exact .one (h.valid v.1 v.2.1)
  | @step i j z w tail v e p ih =>
    have d := List.nodup_cons.mp nd
    obtain ⟨u,mu,zu⟩ := p.first
    have ne : a.key i ≠ a.key z := fun q =>
      d.1 (List.mem_map.mpr ⟨(z,u),mu,q.symm⟩)
    have ij : a.Across i j := by rw [v.2.2];exact h.valid v.1 v.2.1
    obtain ⟨mj,jt,_,_⟩ := h.pairFacts ij.swap
    have sj := (listed.mp mj).1
    have sz := (listed.mp zu.1).1
    have jg : j ≠ a.g := by
      intro eq
      rcases guard with ig|absent
      · exact (h.pairFacts ij).2.2.1 (ig.trans eq.symm)
      exact absent (List.mem_cons.mpr (.inl ((congrArg a.key eq.symm).trans ij.1)))
    have safe : a.key a.g ∉ keys a.key tail := by
      rcases guard with ig|absent
      · rw [←ig];exact d.1
      exact fun m => absent (List.mem_cons_of_mem _ m)
    have r : stays a.cells (· = a.g) j := ⟨sj,jg⟩
    have q : a.mate j = z := e
    have s : stays a.cells (· = a.g) z := q ▸ h.matching.maps j r
    have m : a.mate z = j := by rw [←q,h.matching.inv j r]
    refine .step ij ⟨sj,sz,jg,s.2,jt,zu.2.1,q,m,fun u => ne (ij.1.symm.trans u),?_,?_⟩ (ih d.2 (.inr safe))
    · rw [←q]; exact h.matching.edge _ r
    · have hit := h.matching.edge z s
      rw [m] at hit
      exact hit

theorem route :
    Route a.Across (a.Join G) a.g (a.mate a.t) a.run ∧
    (keys a.key a.run).Nodup ∧ a.run.length ≤ a.units.length := by
  obtain ⟨r,n,l⟩ := h.deck.walked h.size
  exact ⟨h.follow r n (.inl rfl),n,l⟩

theorem reversed :
    Route a.Across (a.Join G) (a.mate a.t) a.g (Route.flipped a.run) ∧
    (keys a.key (Route.flipped a.run)).Nodup ∧ (Route.flipped a.run).length ≤ a.units.length := by
  obtain ⟨r,n,l⟩ := h.route
  rw [aligned r]
  exact ⟨r.reverse (fun _ _ a => a.swap) (fun _ _ b => b.swap),(List.reverse_perm _).nodup_iff.mpr n,
    by simpa only [Route.flipped,List.length_map,List.length_reverse] using l⟩

#print axioms route
#print axioms reversed
#print axioms deck
#print axioms size
#print axioms follow
end Layout
end Tiles
end BoardWalk
