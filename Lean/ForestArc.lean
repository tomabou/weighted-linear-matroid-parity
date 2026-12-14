import ForestLine
import ForestWatch

/-!
Extract the full segment *from the first collision returned on input*.
No particular positions of the last common sender or of the first
pivot are assumed, and one branch is allowed to be empty.
-/
namespace ForestLine
open Lean.Grind ParityCode ParityPrice ParityPriceRead ParityGrowth
  ParityGrowthSolve ParityGrowthFork ParityGrowthLift ParitySenderTrack
  ParityPricePlain ForestChain
variable {F P : Type} {u : Input F P}
  [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  (w : Certificate u sc t z)

structure Arc (u : Input F P) (sc : Scalars P) (t : ParityInit.Table Nat F)
    (z : Result P) (i j x y : Nat) (A : Nat → Prop)
    (a : Segment Nat (ids u) (coeff t.B) A) : Prop where
  pay : a.Price sc z.h
  entry : z.h i + z.h a.b.last = 0
  exit : z.h j + z.h a.f.last = 0
  edge : ParityNonzero.edge t.M t.B t.N i a.b.last
  gate : (frame u t.B z.h z.forest).role a.b.last ≠ .plus
  point : ∀ k, a.point k ↔ A (k/2)
  above : ∀ k, A k → ForestPlain.level z.forest (i/2) < ForestPlain.level z.forest k
  ends : ∀ q, q = x ∨ q = y → a.point q ∨ q = i ∨ q = j

theorem deeper {i x : Nat} {xs : List Nat} (p : Way (newUnits u sc w) i xs x)
    (k : Nat) (hk : k ∈ xs.map (block u)) :
    ForestPlain.level z.forest (i/2) < ForestPlain.level z.forest k := by
  obtain ⟨r,hr,_⟩ := prior p hk
  change z.forest.parent k = some r at hr
  have high := higherThan p hk
  change z.forest.depth (block u i) < z.forest.depth k at high
  have si := ParitySenderTrack.start p
  have bi : block u i = i/2 := saved u (t:=t) (z:=z) si
  rw [bi] at high
  simp only [ForestPlain.level,hr,reduceCtorEq,↓reduceIte]
  split <;> omega

theorem arc {i j x y : Nat} {xs ys : List Nat}
    (l : Way (newUnits u sc w) i xs x) (q : Way (newUnits u sc w) j ys y)
    (same : i/2 = j/2) (nonempty : xs ≠ [])
    (dis : ∀ k ∈ xs.map (block u), k ∉ ys.map (block u))
    (meet : z.h x + z.h y = 0) :
    ∃ A, ∃ a : Segment Nat (ids u) (coeff t.B) A, Arc u sc t z i j x y A a := by
  obtain ⟨A,a,pa⟩ := route w l nonempty
  have ax : a.point x := by rw [←pa.last]; exact .inl a.f.terminal
  by_cases empty : ys = []
  · subst ys
    cases q
    refine ⟨A,a,pa.pay,pa.entry,?_,pa.edge,pa.gate,pa.point,?_,?_⟩
    · rw [pa.last,AddCommMonoid.add_comm,meet]
    · exact fun k hk => deeper w l k ((pa.area k).mp hk)
    intro k e
    grind
  obtain ⟨B,b,pb⟩ := route w q empty
  have by' : b.point y := by rw [←pb.last]; exact .inl b.f.terminal
  have ab : Apart A B := fun k ak bk => dis _ ((pa.area k).mp ak) ((pb.area k).mp bk)
  have apart : Apart a.point b.point := fun k ak bk =>
    ab _ ((pa.point k).mp ak) ((pb.point k).mp bk)
  let c := a.bridge b ab apart
  refine ⟨_,c,a.bridgePrice b apart ab pa.pay pb.pay (by rw [pa.last,pb.last,meet]),
    pa.entry,pb.entry,pa.edge,pa.gate,?_,?_,?_⟩
  · intro k
    exact (a.bridgePoint b apart ab k).trans (or_congr (pa.point k) (pb.point k))
  · rintro k (ak|bk)
    · exact deeper w l k ((pa.area k).mp ak)
    rw [same]
    exact deeper w q k ((pb.area k).mp bk)
  intro k hk
  left
  apply (a.bridgePoint b apart ab k).mpr
  rcases hk with rfl|rfl
  · exact .inl ax
  exact .inr by'

structure Meeting (u : Input F P) (sc : Scalars P) (t : ParityInit.Table Nat F)
    (z : Result P) (i j : Nat) (A : Nat → Prop)
    (a : Segment Nat (ids u) (coeff t.B) A) : Prop extends Arc u sc t z i j z.x z.y A a where
  left : (frame u t.B z.h z.forest).role i = .plus
  right : (frame u t.B z.h z.forest).role j = .plus
  same : i/2 = j/2
  sourceAt : i ≠ j → source t.B (i/2) = true
  first : (frame u t.B z.h z.forest).role z.x = .plus
  second : (frame u t.B z.h z.forest).role z.y = .plus
  distinct : z.x/2 ≠ z.y/2
  tight : z.h z.x + z.h z.y = 0

include w in
theorem extract (v : ParityPriceEvent.Valid u sc t) (common : ParityRaw.common u z) :
    ∃ i j A, ∃ a : Segment Nat (ids u) (coeff t.B) A, Meeting u sc t z i j A a := by
  obtain ⟨i,j,xs,ys,c,kind⟩ := classify u sc v w common
  have l : Way (newUnits u sc w) i xs z.x := c.left
  have q : Way (newUnits u sc w) j ys z.y := c.right
  have si := ParitySenderTrack.start l
  have sj := ParitySenderTrack.start q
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
  have meet := ((crossing u (t:=t) (h:=z.h) (τ:=z.time) diff).mp edge).2
  have distinct : ((xs ++ ys.reverse).map (block u)).Nodup := c.unique
  rw [List.map_append,List.map_reverse,List.nodup_append] at distinct
  have dis (k : Nat) (left : k ∈ xs.map (block u)) (right : k ∈ ys.map (block u)) : False :=
    distinct.2.2 _ left _ (List.mem_reverse.mpr right) rfl
  by_cases h : xs = []
  · have ne' : ys ≠ [] := by
      intro nil
      have pos := c.nonempty
      simp [h,nil] at pos
    obtain ⟨A,a,d⟩ := arc w q l same.symm ne' (fun k m n => dis k n m)
      (by rw [AddCommMonoid.add_comm,meet])
    have flipped : Arc u sc t z j i z.x z.y A a :=
      ⟨d.pay,d.entry,d.exit,d.edge,d.gate,d.point,d.above,fun k e => d.ends k e.symm⟩
    exact ⟨j,i,A,a,flipped,sj,si,same.symm,fun e => same ▸ src e.symm,sx,sy,diff,meet⟩
  obtain ⟨A,a,d⟩ := arc w l q same h dis meet
  exact ⟨i,j,A,a,d,si,sj,same,src,sx,sy,diff,meet⟩
#print axioms deeper
#print axioms arc
#print axioms extract

end ForestLine
