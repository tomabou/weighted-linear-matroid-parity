import ForestInside

/-!
Identify the chosen gate and consumed set by ordinary functions of
the ordered path lists. Gate identification uses uniqueness of the
old sender at a fixed tight receiver, not a uniqueness assumption on
the merged state.
-/
namespace ForestLine
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ParitySenderTrack ParityGrowthLift ParityGrowthFork ForestChain ParityPricePlain
variable {F P : Type} {u : Input F P}
  [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  {w : Certificate u sc t z} {x y i j : Nat} {xs ys : List Nat}
  {A : Nat → Prop} {a : Segment Nat (ids u) (coeff t.B) A}

theorem mapIds (p : Way (newUnits u sc w) i xs x) :
    xs.map (block u) = idsOf xs := by
  unfold idsOf
  induction p with
  | last => rfl
  | @next i j js x sj _ _ ih =>
    have bj : block u j = j/2 := saved u (t:=t) (z:=z) sj
    rw [List.map_cons,List.map_cons,bj,ih]

theorem mouthExact (p : Way (newUnits u sc w) i xs x)
    (v : Route u sc t z i x xs A a) : a.b.last = mouth z xs := by
  let g := a.b.last
  have si := ParitySenderTrack.start p
  have bi : block u i = i/2 := saved u (t:=t) (z:=z) si
  have inside : g/2 ∈ xs.map (block u) :=
    (v.area _).mp ((v.point _).mp (.inr a.b.terminal))
  obtain ⟨r,hp,_,pos⟩ := prior p inside
  change z.forest.parent (g/2) = some r at hp
  obtain ⟨mem,_,same,e,sr,lt⟩ := w.law.ok _ _ hp
  have gate : g = z.forest.gate (g/2) := Classical.byContradiction (fun ne =>
    v.gate ((plus u t.B z.h z.forest g).mpr ⟨mem,.inr ⟨by rw [hp]; simp,ne⟩⟩))
  have diff : r/2 ≠ z.forest.gate (g/2)/2 := by
    rw [same]; intro he; rw [he] at lt; omega
  have tight := ((crossing u diff).mp e).2
  rw [←gate] at tight
  have ir : i = r := by
    apply ParityUnits.unique_senders (oldUnits u sc w) _ _ si sr
    change z.h i = z.h r
    have hh : z.h i + z.h g = 0 := v.entry
    grind
  subst r
  rcases pos with ⟨_,k,ks,hxs,eq⟩|pos
  · have first : block u k = k/2 := by
      have m := mapIds p
      rw [hxs,idsOf,List.map_cons,List.map_cons] at m
      exact (List.cons.inj m).1
    change g/2 = block u k at eq
    change g = z.forest.gate (xs.headD 0/2)
    rw [hxs,List.headD_cons,←first,←eq]
    exact gate
  exact (Nat.lt_irrefl _ (higherThan p pos)).elim

theorem arcAt (l : Way (newUnits u sc w) i xs x) (q : Way (newUnits u sc w) j ys y)
    (same : i/2 = j/2) (nonempty : xs ≠ [])
    (dis : ∀ k ∈ xs.map (block u), k ∉ ys.map (block u))
    (meet : z.h x + z.h y = 0) :
    ∃ A, ∃ a : Segment Nat (ids u) (coeff t.B) A, Arc u sc t z i j x y A a ∧
      (∀ k, A k ↔ k ∈ idsOf xs ∨ k ∈ idsOf ys) ∧ a.b.last = mouth z xs := by
  obtain ⟨A,a,pa⟩ := route w l nonempty
  have ax : a.point x := by rw [←pa.last]; exact .inl a.f.terminal
  by_cases empty : ys = []
  · subst ys
    cases q
    refine ⟨A,a,⟨pa.pay,pa.entry,?_,pa.edge,pa.gate,pa.point,?_,?_⟩,?_,mouthExact (a:=a) l pa⟩
    · rw [pa.last,AddCommMonoid.add_comm,meet]
    · exact fun k hk => deeper w l k ((pa.area k).mp hk)
    · intro k e; grind
    intro k
    rw [pa.area,mapIds l]
    simp [idsOf]
  obtain ⟨B,b,pb⟩ := route w q empty
  have by' : b.point y := by rw [←pb.last]; exact .inl b.f.terminal
  have ab : Apart A B := fun k ak bk => dis _ ((pa.area k).mp ak) ((pb.area k).mp bk)
  have apart : Apart a.point b.point := fun k ak bk =>
    ab _ ((pa.point k).mp ak) ((pb.point k).mp bk)
  let c := a.bridge b ab apart
  refine ⟨_,c,⟨a.bridgePrice b apart ab pa.pay pb.pay (by rw [pa.last,pb.last,meet]),
    pa.entry,pb.entry,pa.edge,pa.gate,?_,?_,?_⟩,?_,mouthExact (a:=a) l pa⟩
  · intro k
    exact (a.bridgePoint b apart ab k).trans (or_congr (pa.point k) (pb.point k))
  · rintro k (ak|bk)
    · exact deeper w l k ((pa.area k).mp ak)
    rw [same]
    exact deeper w q k ((pb.area k).mp bk)
  · intro k hk
    left
    apply (a.bridgePoint b apart ab k).mpr
    rcases hk with rfl|rfl
    · exact .inl ax
    exact .inr by'
  intro k
  change A k ∨ B k ↔ _
  rw [pa.area,pb.area,mapIds l,mapIds q]

theorem orient (l : Way (newUnits u sc w) i xs x) (q : Way (newUnits u sc w) j ys y)
    (same : i/2 = j/2) (src : i ≠ j → source t.B (i/2) = true)
    (order : (x = z.x ∧ y = z.y) ∨ (x = z.y ∧ y = z.x))
    (nonempty : xs ≠ [])
    (dis : ∀ k ∈ xs.map (block u), k ∉ ys.map (block u))
    (edge : ParityNonzero.edge t.M t.B t.N x y)
    (diff : z.x/2 ≠ z.y/2)
    (meet : z.h x + z.h y = 0) :
    ∃ b : Post w, Chosen w b i j x y xs ys := by
  obtain ⟨A,a,m,ids,gate⟩ := arcAt l q same nonempty dis meet
  have base : Meeting u sc t z i j A a := by
    have si := ParitySenderTrack.start l
    have sj := ParitySenderTrack.start q
    have sx := ParitySenderTrack.finish l
    have sy := ParitySenderTrack.finish q
    rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨m,si,sj,same,src,sx,sy,diff,meet⟩
    have flip : Arc u sc t z i j z.x z.y A a :=
      ⟨m.pay,m.entry,m.exit,m.edge,m.gate,m.point,m.above,fun k e => m.ends k e.symm⟩
    exact ⟨flip,si,sj,same,src,sy,sx,diff,by rwa [AddCommMonoid.add_comm]⟩
  have nd : (idsOf xs ++ idsOf ys).Nodup := by
    rw [←mapIds l,←mapIds q,List.nodup_append]
    exact ⟨simple l,simple q,fun k hk j hj eq => dis k hk (eq.symm ▸ hj)⟩
  have away : i/2 ∉ idsOf xs ++ idsOf ys := fun h =>
    Nat.lt_irrefl _ (m.above _ ((ids _).mpr (List.mem_append.mp h)))
  by_cases eq : i = j
  · obtain ⟨b,h,lines,p,g⟩ := equalReady w base eq
    refine ⟨b,l,q,same,src,order,edge,meet,nonempty,nd,away,?_,?_,?_,h⟩
    · intro k; simp [lines,consumed,ids k,eq]
    · rw [ite_eq_left eq,p]
    rw [ite_eq_left eq,g,gate]
  obtain ⟨b,h,lines,p,g⟩ := differentReady w base eq
  refine ⟨b,l,q,same,src,order,edge,meet,nonempty,nd,away,?_,?_,?_,h⟩
  · intro k
    rw [lines,consumed]
    have := ids k
    grind
  · rw [ite_eq_right eq,p]
  rw [ite_eq_right eq,g]

theorem chosen (v : ParityPriceEvent.Valid u sc t)
    (w : Certificate u sc t z) (common : ParityRaw.common u z) :
    ∃ b : Post w, ∃ i j x y xs ys, Chosen w b i j x y xs ys := by
  obtain ⟨i,j,xs,ys,c,kind⟩ := classify u sc v w common
  have l : Way (newUnits u sc w) i xs z.x := c.left
  have q : Way (newUnits u sc w) j ys z.y := c.right
  have sx := ParitySenderTrack.finish l
  have sy := ParitySenderTrack.finish q
  have same : i/2 = j/2 := by rcases kind with rfl|k; exact rfl; exact k.2.1
  have src : i ≠ j → source t.B (i/2) = true := fun ne => (kind.resolve_left ne).2.2
  obtain ⟨⟨ne,_,_⟩,edge,_⟩ := ParitySenderScan.found _ _
    (ParityExplore.dis (ParityGrowthLift.valid u sc v w)) (ParityGrowthLift.meet u sc v w)
  have diff : z.x/2 ≠ z.y/2 := by
    change (extendFrame u t z).block z.x ≠ (extendFrame u t z).block z.y at ne
    rw [saved u (t:=t) (z:=z) sx,saved u (t:=t) (z:=z) sy] at ne
    exact ne
  obtain ⟨nz,meet⟩ := (crossing u (t:=t) (h:=z.h) (τ:=z.time) diff).mp edge
  have distinct : ((xs ++ ys.reverse).map (block u)).Nodup := c.unique
  rw [List.map_append,List.map_reverse,List.nodup_append] at distinct
  have dis (k : Nat) (left : k ∈ xs.map (block u)) (right : k ∈ ys.map (block u)) : False :=
    distinct.2.2 _ left _ (List.mem_reverse.mpr right) rfl
  by_cases h : xs = []
  · have ne' : ys ≠ [] := by
      intro nil
      have pos := c.nonempty
      simp [h,nil] at pos
    obtain ⟨b,hb⟩ := orient q l same.symm (fun e => same ▸ src e.symm) (.inr ⟨rfl,rfl⟩)
      ne' (fun k m n => dis k n m) nz.symm diff (by rw [AddCommMonoid.add_comm,meet])
    exact ⟨b,j,i,z.y,z.x,ys,xs,hb⟩
  obtain ⟨b,hb⟩ := orient l q same src (.inl ⟨rfl,rfl⟩) h dis nz diff meet
  exact ⟨b,i,j,z.x,z.y,xs,ys,hb⟩
#print axioms mapIds
#print axioms mouthExact
#print axioms arcAt
#print axioms orient
#print axioms chosen

end ForestLine
