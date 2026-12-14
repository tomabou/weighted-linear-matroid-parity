import PortChartBoundaryCore

/-! Under uniqueness of the installed support matching, a nonzero
old cell and its transposed new inverse cell identify one *actual*
matched pair.  This proof uses no claim about unmatched zeroes. -/
namespace PortChart.Boundary
open Lean.Grind ParityRank ParityBridge ParityInsertAug ParityNonzero
set_option maxHeartbeats 3800000
set_option maxRecDepth 7100
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] {M N : Nat→Nat→F} {X Y R C Z : List Nat}
  {x y i j r t : Nat}

open ParityConnectPivot

theorem initialProduct (nx : X.Nodup) (fresh : ∀y∈C,y∉X) :
    Product X X C M M := by
  intro a ma y my
  rw [show column X M a y=M a y from ite_eq_right (fresh y my)]
  rw [←ParityCheck.pick X (fun i=>M i y) a ma nx]
  apply congr_lin
  intro b mb
  simp only [column,mb,ite_true,eq_comm]

theorem permutedFree (ex : Exchange X Y R C) (bas : Basis (column X M) X Y)
    (nx : X.Nodup) (prd : ∀L,Product X Y L M N)
    (mr : x∈R) (mc : y∈C) (xx : x∉Y) (nz : N y x≠0) :
    ParityRank.Free M (R.erase x) (C.erase y) := by
  obtain ⟨L,l,r⟩:=ex.parts
  have my : y∈Y := r.symm.subset (List.mem_append.mpr (.inr mc))
  have u:=ParityPivotDual.replace_free (G:=N) bas
    (fun a ma=>prd [x] a ma x (by simp)) my nz
  have xr : X.Perm ((x::L)++R.erase x):=
    (l.trans ((List.perm_cons_erase mr).append_left L)).trans List.perm_middle
  have yr : (Y.erase y).Perm (L++C.erase y):=
    ((List.perm_cons_erase my).symm.trans ((r.trans
      ((List.perm_cons_erase mc).append_left L)).trans List.perm_middle)).cons_inv
  have nd : (x::Y.erase y).Nodup:=List.nodup_cons.mpr
    ⟨fun e=>xx (List.mem_of_mem_erase e),bas.2.1.erase _⟩
  have sz : X.length=(x::Y.erase y).length:=bas.1.symm.trans
    (List.perm_cons_erase my).length_eq
  have z : (x::Y.erase y).Perm ((x::L)++C.erase y) := yr.cons x
  apply ParityPeel.complement (initialProduct (M:=M) nx ex.fresh) xr
    (fun _ m=>List.mem_of_mem_erase m)
  refine ⟨(sz.trans z.length_eq).symm,z.nodup_iff.mp nd,?_⟩
  intro v van a ma
  apply u v _ a (z.symm.subset ma)
  intro b mb
  exact (lin_perm _ z).trans (van b mb)

theorem forced (ex : Exchange X Y R C) (bas : Basis (column X M) X Y)
    (nx : X.Nodup) (prd : ∀L,Product X Y L M N)
    (mr : x∈R) (mc : y∈C) (xx : x∉Y) (nz : N y x≠0)
    (edge : M x y≠0) {f : Nat→Nat} (unique : Only M R C f) : f x=y := by
  have reg:=permutedFree ex bas nx prd mr mc xx nz
  have nd:=exchangeND ex nx bas.2.1
  have ⟨nr,nc,dis⟩:=List.nodup_append.mp nd
  have sz := (ParityConnectPivot.length ex).mp bas.1.symm
  have sr:=(List.perm_cons_erase mr).length_eq
  have sc:=(List.perm_cons_erase mc).length_eq
  have len : (R.erase x).length=(C.erase y).length := by
    simp only [List.length_cons] at sr sc
    omega
  have bnd : (R.erase x++C.erase y).Nodup := List.nodup_append.mpr
    ⟨nr.erase _,nc.erase _,fun i hi j hj=>dis i (List.mem_of_mem_erase hi)
      j (List.mem_of_mem_erase hj)⟩
  obtain ⟨m,mm⟩:=from_minor bnd (free_minor _ _ _ (nr.erase _) (nc.erase _) len reg)
  have rp:=List.perm_cons_erase mr
  have ext:=grow ((rp.append_right C).nodup_iff.mp nd) mc edge mm
  have t : Pair M R C (splice x y m) := by
    refine ⟨fun i mi=>ext.row i (rp.subset mi),fun j mj=>?_⟩
    exact (ext.col j mj).imp_left (fun e=>rp.symm.subset e)
  rw [←unique.2 _ t x mr]
  simp [splice]

#print axioms initialProduct
#print axioms permutedFree
#print axioms forced
end PortChart.Boundary
