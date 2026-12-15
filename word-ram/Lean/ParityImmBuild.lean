import ParityImmReady
import ParityImmDual

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
/-! The explicit post-merge table for either orientation. There is
no assumption that the two nonzero contacts are in the same column. -/
namespace ImmBuild
open Lean.Grind ParityCode ParityPrice ParityGrowthSolve ParityPricePlain
  ParityPriceMotion ParityBud ParityPad ParityCollision ParityBridge ImmReady
  ParityProjection ParityNonzero
variable {F P : Type} (u : Input F P) [Field F]
  (t : ParityInit.Table Nat F) (z : Result P) (r g a : Nat)

def row := if r ∈ t.B then T u else D u
def col := if r ∈ t.B then D u else T u
def table := if r ∈ t.B then ImmMatrix.L t.M r g a (T u) (D u)
             else turn (ImmMatrix.L (turn t.M) r g a (T u) (D u))
def aux := ParityInsert.extendK (table u t r g a) (fun _ _ => 0) (row u t r) (col u t r) []
def E := edge (table u t r g a) (t.B++[row u t r]) (t.N++[col u t r])
variable [IntModule P] [LE P] [DecidableEq F]
def G [LT P] := ImmDual.graph (E u t r g a) S (fun _ => z.time) (cuts u t)
  (physical u t z.h z.time) (T u) (D u) g

variable {t z r g a} (b : Ready u t z r g a)
  [DecidableLE P] (sc : Scalars P) (v : ParityPriceEvent.Valid u sc t)

omit [DecidableEq F] in
theorem dis (v : ParityPriceEvent.Valid u sc t) : ∀ i ∈ t.B, i ∉ t.N := by
  have h := (List.nodup_append.mp (v.part.nodup_iff.mp (nd u))).2.2
  exact fun i hi hj => h _ hi _ hj rfl

include b v in
theorem info :
    ImmDual.Info S (cuts u t) (physical u t z.h z.time) (T u) (D u) g a t.B t.N := by
  refine ⟨b.nd,b.off,b.eq,?_,?_,?_⟩
  · intro m
    have := b.off _ m g (by simp)
    simp [S] at this
  · exact fun m => fresh u _ (.inl rfl) (v.part.mem_iff.mpr m)
  · exact fun m => fresh u _ (.inr rfl) (v.part.mem_iff.mpr m)

include b v in
theorem other :
    ImmDual.Info S (cuts u t) (physical u t z.h z.time) (T u) (D u) g a t.N t.B := by
  have p := info u b sc v
  exact ⟨p.nd,p.off,p.same,p.fresh,fun h => p.newT (List.perm_append_comm.mem_iff.mp h),
    fun h => p.newD (List.perm_append_comm.mem_iff.mp h)⟩

omit [IntModule P] [LE P] [DecidableEq F] [DecidableLE P] in
theorem direct (x : r ∈ t.B) (i j : Nat) :
    E u t r g a i j ↔ edge (ImmMatrix.L t.M r g a (T u) (D u))
      (T u::t.B) (D u::t.N) i j := by
  simp only [E,edge,table,row,col,if_pos x,List.mem_append,List.mem_cons]
  grind

omit [IntModule P] [LE P] [DecidableEq F] [DecidableLE P] in
theorem flip (x : r ∉ t.B) (i j : Nat) :
    E u t r g a i j ↔ edge (ImmMatrix.L (turn t.M) r g a (T u) (D u))
      (T u::t.N) (D u::t.B) i j := by
  simp only [E,edge,table,row,col,if_neg x,List.mem_append,List.mem_cons,turn]
  grind

include b v in
theorem rep :
    Represents (matrix u) u.rows t.B t.N [row u t r] [col u t r] (table u t r g a) (aux u t r g a) ∧
    (∀ i j, table u t r g a i j ≠ 0 → i ∈ t.B++[row u t r] ∧ j ∈ t.N++[col u t r]) ∧
    schur (table u t r g a) (row u t r) (col u t r) = t.M := by
  rcases b.orient with m|m
  · simp only [aux,table,row,col,if_pos m.row]
    exact ⟨ImmMatrix.rep m v.rep,ImmMatrix.support_append m,ImmMatrix.schur_eq m⟩
  · have x : r ∉ t.B := fun e => dis u sc v r e m.row
    simp only [aux,table,row,col,if_neg x]
    exact ⟨ImmMatrix.rep_row m v.rep,ImmMatrix.support_turn m,ImmMatrix.schur_turn m⟩

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

include b v in
omit [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem paths : ImmPath.Paths (G u t z r g a) (T u) (D u) g a := by
  rcases b.orient with m|m
  · exact (ImmDual.paths m (info u b sc v) (fun _ => z.time) (direct u m.row)).2.2.2
  · have x : r ∉ t.B := fun e => dis u sc v r e m.row
    exact (ImmDual.paths m (other u b sc v) (fun _ => z.time) (flip u x)).2.2.2

variable [DecidableEq P] (w : Certificate u sc t z)
include v b w in
theorem valid (i j : Nat) (e : E u t r g a i j) :
    sep (ImmDual.sets S (T u) g a) (ImmDual.prices (fun _ => z.time) g) (g/2::cuts u t) i j ≤
      ImmDual.height (physical u t z.h z.time) (T u) (D u) g i +
      ImmDual.height (physical u t z.h z.time) (T u) (D u) g j := by
  rcases b.orient with m|m
  · exact (ImmDual.dual m (info u b sc v) (direct u m.row) (q:=fun _ => z.time)
      w.df (fun _ _ => w.nn)).feasible _ _ e
  · have x : r ∉ t.B := fun e => dis u sc v r e m.row
    have df (i j : Nat) (nz : turn t.M i j ≠ 0) :
        sep S (fun _ => z.time) (cuts u t) i j ≤
          physical u t z.h z.time i + physical u t z.h z.time j := by
      rw [ParityTight.sep_symm,AddCommMonoid.add_comm]
      exact w.df _ _ nz
    exact (ImmDual.dual m (other u b sc v) (flip u x) (q:=fun _ => z.time)
      df (fun _ _ => w.nn)).feasible _ _ e

def dual (b : Ready u t z r g a) (sc : Scalars P) (v : ParityPriceEvent.Valid u sc t)
    (w : Certificate u sc t z) : ParityTight.Dual (G u t z r g a) (E u t r g a) Nat (Lex P) where
  h := ImmDual.height (physical u t z.h z.time) (T u) (D u) g
  S := ImmDual.sets S (T u) g a
  q := ImmDual.prices (fun _ => z.time) g
  cs := g/2 :: cuts u t
  nonneg := by
    intro k _
    unfold ImmDual.prices
    split
    · exact Std.le_refl _
    · exact w.nn
  feasible := valid u b sc v w
  edge := by
    intro i j
    rw [ImmDual.extend _ _ _ _ _ _ _ _ (info u b sc v).fresh]
    rfl
  pos := by
    intro c
    constructor
    · rintro ⟨k,hk,pos,e⟩
      have ne : k ≠ g/2 := fun e => (info u b sc v).fresh (e ▸ hk)
      exact ⟨k,List.mem_cons_of_mem _ hk,by rwa [ImmDual.prices,if_neg ne],
        by simpa only [ImmDual.sets,if_neg ne]⟩
    · rintro ⟨k,hk,pos,e⟩
      have ne : k ≠ g/2 := by intro f; rw [ImmDual.prices,if_pos f] at pos; grind
      exact ⟨k,(List.mem_cons.mp hk).resolve_left ne,w.pos,
        by simpa only [ImmDual.sets,if_neg ne] using e⟩

#print axioms dis
#print axioms info
#print axioms other
#print axioms direct
#print axioms flip
#print axioms rep
#print axioms paths
#print axioms valid
end ImmBuild
