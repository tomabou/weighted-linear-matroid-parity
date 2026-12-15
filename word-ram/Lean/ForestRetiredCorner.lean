import ForestCorner
import BoardRedirect

/-!
# Noncancellation of a post-retirement Schur corner

Under the old support and three absent entries the *two-by-two*
determinant survives. It is not necessary that all four entries
of the new square be nonzero, or that either old zero persist.
-/
namespace BoardCalendar
open Lean.Grind ParityCode ParityGuard ParityPrice ForestLine.Executable
  ParityBud RebuildGeometry RebuildLive RebuildBorderShape
  RebuildRetire RebuildBorder
open ForestLine (Touch)
open RebuildMove (bud tip)
variable {F P : Type} [Field F]
  {s : Log F P} {c : Shelf F} {i j r g d t k z : Nat}

theorem crossSchur (sp : c.Sparse)
    (row : i ∈ c.rows) (j : Nat) :
    cross (schur c.M t d) i j = schur c.M t d i j := by
  have zero (x : Nat) : c.M x i = 0 := Classical.byContradiction
    (fun e => Shelf.noCross sp row (sp.2 x i e).2)
  simp only [cross,schur,zero,Field.div_eq_mul_inv]
  grind

theorem detSchur (sp : c.Sparse) (pay : c.M t d ≠ 0)
    (rg : c.M r g ≠ 0) (zd : c.M z d ≠ 0) (tj : c.M t j ≠ 0)
    (rj : ¬Touch c.M r j) (zg : ¬Touch c.M z g) (zj : ¬Touch c.M z j) :
    let N := schur c.M t d
    cross N r g * cross N z j ≠ cross N r j * cross N z g := by
  dsimp only
  rw [crossSchur sp (sp.2 _ _ rg).1, crossSchur sp (sp.2 _ _ zd).1,
      crossSchur sp (sp.2 _ _ rg).1, crossSchur sp (sp.2 _ _ zd).1]
  have zero₁ : c.M r j = 0 := Classical.byContradiction (fun h => rj (.inl h))
  have zero₂ : c.M z g = 0 := Classical.byContradiction (fun h => zg (.inl h))
  have zero₃ : c.M z j = 0 := Classical.byContradiction (fun h => zj (.inl h))
  have hit : schur c.M t d z j ≠ 0 := schurHit sp pay (.inr zd) (.inl tj) zj
  have neq : c.M r g * schur c.M t d z j ≠ 0 := by grind
  simp only [schur,zero₁,zero₂,zero₃,Field.div_eq_mul_inv] at neq ⊢
  grind

variable [IntModule P] {b : RebuildLive.State F (Lex P)}
  {m : k ∈ b.w.keys}

theorem retiredCorner (ds : Displays s b) (sp : s.desk.shelf.Sparse)
    (br : Border (retired b k m) b k)
    (hr : r ∈ (retired b k m).w.panel) (hg : g ∈ (retired b k m).w.panel)
    (hj : j ∈ (retired b k m).w.panel) (hz : z ∈ (retired b k m).w.panel)
    (rd : Touch b.M r (bud b.w k)) (tj : Touch b.M (tip b.w k) j)
    (dz : Touch b.M (bud b.w k) z) (rg : Touch b.M r g)
    (rj : ¬Touch b.M r j) (gz : ¬Touch b.M g z) (jz : ¬Touch b.M j z) :
    let N := (retired b k m).M
    cross N r g * cross N j z ≠ cross N r j * cross N g z := by
  dsimp only
  have pay : s.desk.shelf.M (R b k) (C b k) ≠ 0 := by rw [ds.matrix]; exact br.nz
  have eq (i : Nat) (mi : i ∈ (retired b k m).w.panel)
      (l : Nat) (ml : l ∈ (retired b k m).w.panel) :
      cross (retired b k m).M i l = cross (schur s.desk.shelf.M (R b k) (C b k)) i l := by
    rw [ds.matrix,cross,cross]
    rw [← br.sch _ mi _ ml,← br.sch _ ml _ mi]
    rfl
  rw [eq _ hr _ hg,eq _ hj _ hz,eq _ hr _ hj,eq _ hg _ hz]
  rw [← ds.matrix] at rd tj dz rg rj gz jz
  unfold bud at rd dz
  unfold tip at tj
  by_cases side : b.w.S k (b.w.t k).1 = true
  · rw [ite_eq_left side] at rd dz tj
    have row := rightOf sp pay rd.symm
    have val := detSchur sp pay (leftOf sp row rg) (rightOf sp pay dz)
      (leftOf sp pay tj) rj (fun e => gz e.symm) (fun e => jz e.symm)
    rw [cross_swap _ j z,cross_swap _ g z]
    exact val
  rw [ite_eq_right side] at rd dz tj
  have col := leftOf sp pay rd.symm
  have val := detSchur sp pay (rightOf sp col rg) (rightOf sp pay tj)
    (leftOf sp pay dz) (fun e => gz e) (fun e => rj e.symm) jz
  rw [cross_swap _ r g,cross_swap _ r j,CommRing.mul_comm (cross _ j r)]
  exact val

#print axioms crossSchur
#print axioms detSchur
#print axioms retiredCorner
end BoardCalendar
