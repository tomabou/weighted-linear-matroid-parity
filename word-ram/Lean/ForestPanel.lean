import ForestMarks
import ForestLanding

/-!
An actual post-contraction ParityExplore.Panel. Both matrices are fixed
by the executed masked insertion. The scanner's block labels on real
senders are precisely the finite dictionary keys, and every field of
Validity is derived for an arbitrary positive-time chronicle.
-/
namespace ForestLine
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ParityBud ParityGuard ForestLine.Executable ParityExplore ParityBridge ParityLayout
variable {F P : Type} {u : Input F P} [Field F] [DecidableEq F]

def borderKernel (M : Nat → Nat → F) (d : List (Nat × Nat)) : Nat → Nat → F :=
  match d with
  | [] => fun _ _ => 0
  | (i,j)::_ => ParityInsert.extendK M (fun _ _ => 0) i j []

def Executable.Choice.inverse (c : Choice) (u : Input F P) (t : ParityInit.Table Nat F)
    (z : Result P) := borderKernel (c.table u t z) (c.slots u t)

namespace Post
variable [IntModule P] [LE P] [DecidableLE P] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  {w : Certificate u sc t z} {q : Post w} {x y g i k : Nat}
  {c : Choice} {s : Pulse P} {D : Nat → Nat}

theorem concrete (v : ParityPriceEvent.Valid u sc t) (h : Readout c q) :
    Represents (ParityPad.matrix u) u.rows t.B t.N
      (dr (q.ds.map q.pairAt)) (dc (q.ds.map q.pairAt)) q.table (c.inverse u t z) := by
  rw [Choice.inverse,h.table,h.slots]
  have live (i : Nat) (hi : i ∈ t.B ++ t.N) : i/2 ∈ ids u :=
    (live_iff u i).mp (v.part.mem_iff.mpr hi)
  have rowT : tip u ∉ t.B++[] := by
    intro h
    exact (fresh (live _ (List.mem_append_left _ (by simpa using h)))).1 rfl
  have colT : tip u ∉ t.N++[] := by
    intro h
    exact (fresh (live _ (List.mem_append_right _ (by simpa using h)))).1 rfl
  have rowD : bud u ∉ t.B++[] := by
    intro h
    exact (fresh (live _ (List.mem_append_left _ (by simpa using h)))).2 rfl
  have colD : bud u ∉ t.N++[] := by
    intro h
    exact (fresh (live _ (List.mem_append_right _ (by simpa using h)))).2 rfl
  rcases q.pivot with ⟨root,_⟩|⟨r,g,pa,pg,_⟩
  · rw [q.noSlots root,table,root]
    exact v.rep
  rw [q.slotsOf pa,pack]
  by_cases row : r.val ∈ t.B
  · simp only [table,pa,pg,ite_eq_left row]
    exact ParityInsert.create_ok v.rep rowT colD false _ _ _ _
  simp only [table,pa,pg,ite_eq_right row]
  exact ParityInsert.create_ok v.rep rowD colT true _ _ _ _

theorem contactIff (v : ParityPriceEvent.Valid u sc t) :
    Touch q.table x y ↔ ParityNonzero.edge q.table
      (t.B++dr (q.ds.map q.pairAt)) (t.N++dc (q.ds.map q.pairAt)) x y := by
  constructor
  · exact Or.imp (fun e => ⟨(q.allSupport v _ _ e).1,(q.allSupport v _ _ e).2,e⟩)
      (fun e => ⟨(q.allSupport v _ _ e).1,(q.allSupport v _ _ e).2,e⟩)
  exact Or.imp (fun e => e.2.2) (fun e => e.2.2)

noncomputable def fullDual (v : ParityPriceEvent.Valid u sc t) (m : q.Market s) :
    ParityTight.Dual (q.marketGraph s) (ParityNonzero.edge q.table
      (t.B++dr (q.ds.map q.pairAt)) (t.N++dc (q.ds.map q.pairAt))) Nat (Lex P) where
  h := s.a
  S := q.area
  q := s.p
  cs := q.cs
  nonneg := m.nonneg
  feasible := fun _ _ e => m.dual.feasible _ _ ((contactIff v).mpr e)
  edge := fun _ _ => and_congr (contactIff v) Iff.rfl
  pos := fun _ => Iff.rfl

noncomputable def panel (v : ParityPriceEvent.Valid u sc t) (h : Readout c q)
    (ch : q.Chronicle c s) (r : q.Ranked c s D) : Panel F (Lex P) where
  B := t.B
  N := t.N
  D := []
  E := []
  U := dr (q.ds.map q.pairAt)
  W := dc (q.ds.map q.pairAt)
  M := q.table
  K := c.inverse u t z
  g := c.chart u t s
  units := indexed h ch r
  graph := q.marketGraph s
  atlas := atlas v h ch r
  dual := fullDual v ch.market
  pts := s.R

theorem validPanel (v : ParityPriceEvent.Valid u sc t) (h : Readout c q)
    (ch : q.Chronicle c s) (r : q.Ranked c s D) (pos : 0 < s.time) :
    Valid u (panel v h ch r) := by
  refine ⟨v.part,?_,q.allSupport v,fun _ sx => sender.mp sx,
    funext (fun i => (ch.market.height i).symm),
    fun _ m _ _ hx hy => sameCut h m hx hy,
    localAtlas v h ch r pos,marksAtlas v h ch r pos,realAtlas v h ch r,concrete v h⟩
  exact ((grouping _ _ _ _).trans ((split_dummy (q.ds.map q.pairAt)).append_left _)).nodup_iff.mpr
    (q.axesNodup v)

theorem landedPanel {b : Capture P} (v : ParityPriceEvent.Valid u sc t)
    (h : Readout (select u z) q) (ch : q.Chronicle (select u z) b.state)
    (r : q.Ranked (select u z) b.state D) :
    Landed u ⟨t,z,b⟩ (panel v h ch r) := by
  refine ⟨rfl,rfl,h.table.symm,rfl,rfl,rfl,fun _ => sender,?_⟩
  intro i hi j hj
  have a := realId (ch.market.pattern.axes _ hi).1
  have d := realId (ch.market.pattern.axes _ hj).1
  change (select u z).blockAt u i = (select u z).blockAt u j ↔
    (if (select u z).group u i then none else some (i/2)) =
      (if (select u z).group u j then none else some (j/2))
  rw [Choice.blockAt,Choice.blockAt]
  split <;> split <;> grind

#print axioms concrete
#print axioms contactIff
#print axioms validPanel
#print axioms landedPanel

end Post
end ForestLine
