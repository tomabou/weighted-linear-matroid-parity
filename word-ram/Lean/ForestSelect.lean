import ForestFirst

/-!
Compute the common-prefix cut, rather than only asserting existence
of suffixes. The input consists of the two parent-chain readouts of
the actual encounter. No search for a certificate is required.
-/
namespace ForestLine
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ParitySenderTrack ParityGrowthLift ParityGrowthFork ParityPricePlain
variable {F P : Type} {u : Input F P}

namespace Executable

structure Cutout where
  i : Nat
  j : Nat
  xs : List Nat
  ys : List Nat
  deriving Repr, DecidableEq

def trim (f : Nat → Nat) : Nat → Nat → List Nat → List Nat → Cutout
  | i,j,a::xs,b::ys =>
    if f a = f b then trim f a b xs ys else ⟨i,j,a::xs,b::ys⟩
  | i,j,xs,ys => ⟨i,j,xs,ys⟩

variable {Q : Type} {g : ParityGuard.Frame Nat Nat Q} {b : ParityUnits.Units g Nat}
  {x y i j : Nat} {xs ys : List Nat}

theorem exactTrim (one : OnlySender b) (p : Way b i xs x) (q : Way b j ys y)
    (base : g.block i = g.block j) (ne : g.block x ≠ g.block y) :
    let a := trim g.block i j xs ys
    Cut b x y a.i a.j a.xs a.ys := by
  induction p generalizing j ys with
  | @last i si =>
    apply join (.last si) q base _ ne (by simp)
    intro ij
    cases pr : b.prev (g.block i) with
    | none => rfl
    | some z => exact False.elim (ij (one i j si (ParitySenderTrack.start q) base ⟨z,pr⟩))
  | @next i a us x sa ea p ih =>
    have si := (b.parent _ _ sa ea).1
    have stopped (neq : i ≠ j) : b.prev (g.block i) = none := by
      cases pr : b.prev (g.block i) with
      | none => rfl
      | some z => exact False.elim (neq (one i j si (ParitySenderTrack.start q) base ⟨z,pr⟩))
    cases q with
    | @last j sj => exact join (.next sa ea p) (.last sj) base stopped ne (by simp [trim])
    | @next j d vs y sd ed q =>
      by_cases same : g.block a = g.block d
      · rw [trim,ite_eq_left same]
        exact ih q same ne
      rw [trim,ite_eq_right same]
      refine join (.next sa ea p) (.next sd ed q) base stopped ne ?_
      intro _ c cs f fs l r
      cases l
      cases r
      exact same

def read (u : Input F P) (z : Result P) : Cutout :=
  let a := ParityRaw.trace u z.forest z.x
  let b := ParityRaw.trace u z.forest z.y
  trim (block u) a.1 b.1 a.2 b.2

structure Choice extends Cutout where
  x : Nat
  y : Nat
  deriving Repr, DecidableEq

def orientCut (z : Result P) (c : Cutout) : Choice :=
  if c.xs = [] then ⟨⟨c.j,c.i,c.ys,c.xs⟩,z.y,z.x⟩ else ⟨c,z.x,z.y⟩

def select (u : Input F P) (z : Result P) := orientCut z (read u z)

variable [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  {w : Certificate u sc t z}

theorem tracePath (v : ParityPriceEvent.Valid u sc t) (w : Certificate u sc t z)
    (h : (extendFrame u t z).role x = .plus) :
    Way (newUnits u sc w) (ParityRaw.trace u z.forest x).1 (ParityRaw.trace u z.forest x).2 x := by
  let p := panel u sc v w
  have ar := ParityEncounter.arrays u sc v w
  have e : track p.units x = ParityRaw.trace u z.forest x := by
    rw [track,ParityRaw.climbs ar,ar.depth,ar.groups]
    rfl
  rw [←e]
  exact (generated p.units h).2

theorem readCut (v : ParityPriceEvent.Valid u sc t) (w : Certificate u sc t z)
    (common : ParityRaw.common u z) :
    let c := read u z
    Cut (newUnits u sc w) z.x z.y c.i c.j c.xs c.ys := by
  obtain ⟨⟨ne,sx,sy⟩,_,_⟩ := ParitySenderScan.found _ _
    (ParityExplore.dis (ParityGrowthLift.valid u sc v w)) (ParityGrowthLift.meet u sc v w)
  exact exactTrim (only u sc w) (tracePath v w sx) (tracePath v w sy) common ne

def Matches (c : Choice) (q : Post w) : Prop :=
  Chosen w q c.i c.j c.x c.y c.xs c.ys

theorem selected (v : ParityPriceEvent.Valid u sc t) (w : Certificate u sc t z)
    (common : ParityRaw.common u z) :
    ∃ q : Post w, Matches (select u z) q := by
  have c := readCut v w common
  generalize hh : read u z = d at c
  obtain ⟨i,j,xs,ys⟩ := d
  change Cut (newUnits u sc w) z.x z.y i j xs ys at c
  have l := c.left
  have r := c.right
  have si := ParitySenderTrack.start l
  have sj := ParitySenderTrack.start r
  have sx := ParitySenderTrack.finish l
  have sy := ParitySenderTrack.finish r
  have same : i/2 = j/2 := by
    have eq := c.share
    rw [saved u (t:=t) (z:=z) si,saved u (t:=t) (z:=z) sj] at eq
    exact eq
  have src : i ≠ j → source t.B (i/2) = true := by
    intro ne
    have no := c.different ne
    rw [saved u (t:=t) (z:=z) si] at no
    exact ((plus u t.B z.h z.forest i).mp si).2.resolve_right (fun h => h.1 no)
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
  rw [select,hh,orientCut]
  by_cases h : xs = []
  · have ne' : ys ≠ [] := by
      intro nil
      have pos := c.nonempty
      simp [h,nil] at pos
    rw [ite_eq_left h]

    exact orient r l same.symm (fun e => same ▸ src e.symm) (.inr ⟨rfl,rfl⟩)
      ne' (fun k m n => dis k n m) nz.symm diff (by rw [AddCommMonoid.add_comm,meet])
  simp only [h,↓reduceIte]
  exact orient l r same src (.inl ⟨rfl,rfl⟩) h dis nz diff meet

#print axioms exactTrim
#print axioms tracePath
#print axioms readCut
#print axioms selected

end Executable
end ForestLine
