import PortChartEnvelope

/-!
# Raw route words and their matching certificates

A selected list consists of actual old *sending* labels, one
per visited old block. The receiver is retained even when it
is to be deleted as the new requested destination.
-/
namespace PortChart.Exit.Branch
open ParitySenderTrack ParitySenderPair ParityGuard ParityUnits ParityBR ParityBRUnique
open ForestLine.Executable (Cutout Fork pointOn)
variable {Q : Type} {g : Frame Nat Nat Q} {u : Units g Nat} {c : Cutout}
  {G : Graph Nat} {v w x y r i j z k : Nat} {as bs W J xs ys : List Nat}
  {A : Atlas u G}

open ParityGrowthFork

structure Seen (u : Units g Nat) (c : Cutout) (v : Nat) : Prop where
  live : g.role v=.plus
  inside : g.block v∈c.keys g.block
  parent : ∃ r,u.prev (g.block v)=some r

structure Roll (u : Units g Nat) (c : Cutout) (W : List Nat) : Prop where
  nd : (W.map g.block).Nodup
  all : ∀ v∈W,Seen u c v

structure Written (A : Atlas u G) (r w : Nat) (c : Cutout) (W : List Nat) : Prop extends Roll u c W where
  target : w∈tail A W
  unique : Unique G (holes (r::tail A W) w)

theorem Seen.switch (h : Seen u c v) (sw : g.role w=.plus) (eq : g.block v=g.block w) :
    Seen u c w := ⟨sw,eq ▸ h.inside,eq ▸ h.parent⟩

theorem Seen.group (A : Atlas u G) (h : Seen u c v) (mi : i∈A.I v++A.J v) :
    g.block i=g.block v := by
  obtain ⟨r,p⟩ := h.parent
  rcases List.mem_append.mp mi with m|m
  · exact ((A.input _ _ h.live p).2.2 _ m).1
  exact ((A.output _ h.live).2 _ m).1

theorem Seen.distinct (h : Seen u c v) (d : Local A) : (A.I v++A.J v).Nodup := by
  obtain ⟨r,p⟩ := h.parent
  refine List.nodup_append.mpr ⟨(d.ins _ _ h.live p).1.nd,(d.out _ h.live).nd,?_⟩
  rintro i mi j mj rfl
  exact ((A.input _ _ h.live p).2.2 _ mi).2.1 mj

theorem Roll.mask (q : Roll u c W) (mi : i∈tail A W) : g.block i∈W.map g.block := by
  obtain ⟨z,mz,h⟩ := List.mem_flatMap.mp mi
  exact List.mem_map.mpr ⟨z,mz,((q.all z mz).group A h).symm⟩

theorem Roll.inside (q : Roll u c W) (mi : i∈tail A W) : g.block i∈c.keys g.block := by
  obtain ⟨z,mz,e⟩ := List.mem_map.mp (q.mask mi)
  exact e ▸ (q.all z mz).inside

theorem Roll.ndOf (q : Roll u c W) (d : Local A) : (tail A W).Nodup := by
  induction W with
  | nil => simp [tail]
  | cons z zs ih =>
    have old := q.all z List.mem_cons_self
    have ⟨off,ns⟩ := List.nodup_cons.mp q.nd
    have post : Roll u c zs := ⟨ns,fun _ m=>q.all _ (List.mem_cons_of_mem _ m)⟩
    rw [tail,List.flatMap_cons]
    refine List.nodup_append.mpr ⟨old.distinct d,ih post,?_⟩
    rintro i h j hj rfl
    exact off ((old.group A h) ▸ post.mask (A:=A) hj)

theorem Roll.proxied (q : Roll u c W) (d : Local A) (outside : g.block r∉c.keys g.block) :
    (r::tail A W).Nodup :=
  List.nodup_cons.mpr ⟨fun m=>outside (q.inside m),q.ndOf d⟩

theorem Twin.seen (p : Twin u r x y xs ys c) (m : v∈xs) :
    Seen u c v := by
  have use : g.block v∈xs.map g.block := List.mem_map_of_mem m
  obtain ⟨t,e,_⟩ := prior p.first use
  exact ⟨pointOn p.first m,(p.focus _).mpr (.inl use),t,e⟩

theorem Twin.rightSeen (p : Twin u r x y xs ys c) (m : v∈ys) :
    Seen u c v := by
  have use : g.block v∈ys.map g.block := List.mem_map_of_mem m
  obtain ⟨t,e,_⟩ := prior p.other use
  exact ⟨pointOn p.other m,(p.focus _).mpr (.inr use),t,e⟩

theorem Twin.prefix (p : Twin u r x y (as++z::xs) ys c)
    (sw : g.role w=.plus) (eq : g.block z=g.block w) : Roll u c (as++[w]) := by
  have m : z∈as++z::xs := List.mem_append_right _ List.mem_cons_self
  have occ := p.seen m
  refine ⟨?_,?_⟩
  · have nd := simple p.first
    rw [List.append_cons as z xs,List.map_append] at nd
    have h := (List.nodup_append.mp nd).1
    simpa only [List.map_append,List.map_cons,List.map_nil,eq] using h
  intro i mi
  rcases List.mem_append.mp mi with inner|last
  · exact p.seen (List.mem_append_left _ inner)
  obtain rfl := List.mem_singleton.mp last
  exact occ.switch sw eq

theorem Twin.suffix (p : Twin u r x y (as++z::xs) ys c)
    (away : g.block z≠g.block c.neck) : Roll u c (ys++z::xs) := by
  have h := p.reverseDistinct away
  rw [List.map_cons,List.cons_append,List.nodup_cons] at h
  refine ⟨by rw [List.map_append];exact h.2,?_⟩
  intro i m
  rcases List.mem_append.mp m with left|right
  · exact p.rightSeen left
  exact p.seen (List.mem_append_right _ right)

theorem unplug (eq : A.I z=[w]) (nd : (r::tail A (ys++z::xs)).Nodup)
    (ok : Unique G (fun i=>i∈r::(tail A ys++arm A z xs))) :
    Unique G (holes (r::tail A (ys++z::xs)) w) := by
  have parts : r::tail A (ys++z::xs) = r::(tail A ys++w::arm A z xs) := by
    simp only [tail,List.flatMap_append,List.flatMap_cons,arm,eq,List.cons_append,
      List.nil_append]
  rw [parts] at nd ⊢
  have move : (r::(tail A ys++w::arm A z xs)).Perm (w::r::(tail A ys++arm A z xs)) :=
    (List.Perm.cons r List.perm_middle).trans (List.Perm.swap ..)
  have miss := (List.nodup_cons.mp (move.nodup_iff.mp nd)).1
  apply retype _ ok
  intro i
  unfold holes
  rw [move.mem_iff,List.mem_cons]
  grind

structure Request (A : Atlas u G) (c : Cutout) (w : Nat) : Prop where
  pick : g.block w∈c.keys g.block
  sender : g.role w=.plus → Lock G (A.J w) ∧ ∀i∈A.I w,g.role i≠.plus
  gate : g.role w≠.plus → g.block w≠g.block c.neck ∧
    ∀ z,Seen u c z → g.block z=g.block w → A.I z=[w]

theorem Twin.writeAt (p : Twin u r x y (as++z::xs) ys c)
    (edge : G.edge x y) (other : g.block x≠g.block y) (d : Local A)
    (req : Request A c w) (eq : g.block z=g.block w) :
    Written A r w c (side g (as++z::xs) ys w) := by
  obtain ⟨l,t⟩ := stopAt (simple p.first) eq
  unfold side
  dsimp only
  rw [l,t]
  obtain ⟨⟨v,front,pr⟩,back⟩ := splitAt p.first
  have sx := finish p.first
  have sy := finish p.other
  split
  next sw =>
    obtain ⟨lock,quiet⟩ := req.sender sw
    have incoming : u.prev (g.block w)=some v := eq ▸ pr
    have upper : u.depth (g.block w)≤u.depth (g.block x) := by
      rw [←eq]
      exact (higher back).1
    have ok := forwardMatch front sw incoming d sx sy other edge upper quiet lock
    refine ⟨p.prefix sw eq,?_,ok.2⟩
    exact List.mem_flatMap.mpr ⟨w,List.mem_append_right _ List.mem_cons_self,
      List.mem_append_right _ (A.output _ sw).1⟩
  next no =>
    have seen := p.seen (List.mem_append_right _ List.mem_cons_self)
    obtain ⟨away,gate⟩ := req.gate no
    have hit := gate _ seen eq
    have diff : g.block z≠g.block c.neck := fun e=>away (eq.symm.trans e)
    have roll := p.suffix diff
    have nd := p.reverseDistinct diff
    have ok := reverseMatch p.other back nd (A.rev _ _ edge) d
    have off : g.block r∉c.keys g.block := by
      intro m
      rcases (p.focus _).mp m with m|m
      · exact Nat.lt_irrefl _ (higherThan p.first m)
      exact Nat.lt_irrefl _ (higherThan p.other m)
    refine ⟨roll,?_,unplug hit (roll.proxied d off) ok.2⟩
    exact List.mem_flatMap.mpr ⟨z,List.mem_append_right _ List.mem_cons_self,
      List.mem_append_left _ (by rw [hit];exact List.mem_cons_self)⟩

theorem Twin.write (p : Twin u r x y xs ys c) (m : g.block w∈xs.map g.block)
    (edge : G.edge x y) (other : g.block x≠g.block y) (d : Local A)
    (req : Request A c w) : Written A r w c (side g xs ys w) := by
  obtain ⟨z,hz,eq⟩ := List.mem_map.mp m
  obtain ⟨as,bs,e⟩ := List.mem_iff_append.mp hz
  subst xs
  exact p.writeAt edge other d req eq

theorem selected (f : Fork u x y c) (p : c.parent g.block u.prev=some r)
    (edge : G.edge x y) (other : g.block x≠g.block y) (d : Local A)
    (req : Request A c w) : Written A r w c (choose g c w) := by
  obtain ⟨a,b⟩ := chamber f p
  unfold choose
  split
  next inside => exact a.write inside edge other d req
  next outside =>
    have on := ((selection f).mp req.pick).resolve_left outside
    exact b.write on (A.rev _ _ edge) other.symm d req

#print axioms Seen.switch
#print axioms Seen.group
#print axioms Seen.distinct
#print axioms Roll.mask
#print axioms Roll.inside
#print axioms Roll.ndOf
#print axioms Roll.proxied
#print axioms Twin.seen
#print axioms Twin.rightSeen
#print axioms Twin.prefix
#print axioms Twin.suffix
#print axioms unplug
#print axioms Twin.writeAt
#print axioms Twin.write
#print axioms selected
end PortChart.Exit.Branch
