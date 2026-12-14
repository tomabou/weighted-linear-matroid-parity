import PortChartRecutCollapse
import PortOwnerShape
import BoardReleaseGuard
namespace PortStrips.Recede
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key Word
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open PortChart.Replay (Untouched hop hopRun jumped)
open PeelArray (Block)
open ForestLine.Executable (Desk Shelf)
open PortRefresh (Plan)
set_option maxHeartbeats 1400000
set_option maxRecDepth 6200
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {t:Table} {u:Input F P} {x y z:Ctrl F P} {sc:Scalars P}
  {r p q i j h l k n N R S T W :Nat} {xs ys zs:List Nat}
  {a b:Desk F P} {rr:PortRoster.Roster}

open PortChart.Exit (Books)
open PortChart.Exit.Station (forgetKey)
open PortChart.Exit.Reopen (tip)
open PortOwnerView (Paired)
variable {w : Books P}

theorem removeMap {f:Nat→Nat}
    (mk:k∈xs) (nd:xs.Nodup) (clear:(xs.map f).Nodup)
    (both:f k=j∨f k=j+1)
    (no:∀z∈xs.map f,z=j∨z=j+1→z=f k) :
    Loss j (xs.map f) ((xs.erase k).map f):=by
  obtain ⟨a,b,rfl⟩:=List.mem_iff_append.mp mk
  have free:k∉a:=fun h=>(List.nodup_append.mp nd).2.2 k h k List.mem_cons_self rfl
  rw [List.erase_append_right _ free,List.erase_cons_head,List.map_append,List.map_append,
    List.map_cons]
  rw [List.map_append,List.map_cons] at clear
  refine ⟨_,_,_,rfl,rfl,?_,both⟩
  intro z hz
  have neq:z≠f k:=(List.nodup_append.mp clear).2.2 z hz (f k) List.mem_cons_self
  have never (eq:z=j∨z=j+1):False:=neq (no z (by rw [List.map_append];exact List.mem_append.mpr (.inl hz)) eq)
  exact ⟨fun e=>never (.inl e),fun e=>never (.inr e)⟩

theorem shrinkRun (sc:Scalars P) (old:Board t u R a x) (plan:Plan t u R x rr b)
    (lo:128≤R) (pair:Paired w) (mk:k∈w.cs) (nd:w.cs.Nodup)
    (ps:a.shelf.Sparse) (bd:∀i∈a.shelf.axes,i<physical u.n)
    (D:a.shelf.D=w.ds.map Prod.fst) (E:a.shelf.E=w.ds.map Prod.snd)
    (D':b.shelf.D=(forgetKey w k).ds.map Prod.fst)
    (E':b.shelf.E=(forgetKey w k).ds.map Prod.snd)
    (B:b.shelf.B=a.shelf.B) (N₀:b.shelf.N=a.shelf.N)
    (top:x.index 34=tip w k) :
    ∃y,Runs sc u (collapse t) x y (collapseFee u.n) ∧ Changed u.n R x y ∧ Board t u R b y:=by
  obtain ⟨j,eq⟩:=pair _ mk
  simp only [Books.ds,forgetKey,List.map_map] at D E D' E'
  have row:(w.link k).1∈a.shelf.D:=by rw [D];exact List.mem_map.mpr ⟨_,mk,rfl⟩
  have col:(w.link k).2∈a.shelf.E:=by rw [E];exact List.mem_map.mpr ⟨_,mk,rfl⟩
  have rev:∀i∈a.shelf.D,∀l∈a.shelf.E,i≠l:=fun i mi l ml ne=>
    Shelf.noCross ps (List.mem_append.mpr (.inr mi)) (ne.symm ▸ List.mem_append.mpr (.inr ml))
  have lr:=bd _ (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr row))))
  have lc:=bd _ (List.mem_append.mpr (.inr (List.mem_append.mpr (.inr col))))
  have want:x.index 34=2*j∨x.index 34=2*j+1:=by
    rw [top,tip];split <;>rcases eq with h|h <;>rw [h] <;> simp
  have room:2*j+1<physical u.n:=by
    rcases eq with h|h
    · rw [h] at lc;exact lc
    rw [h] at lr;exact lr
  have nr:=(List.nodup_append.mp (List.nodup_append.mp ps.1).1).2.1
  have nc:=(List.nodup_append.mp (List.nodup_append.mp ps.1).2.1).2.1
  rw [D] at nr
  rw [E] at nc
  apply collapseRun sc old plan lo want room _ _ B N₀
  · rw [D,D']
    apply removeMap mk nd nr
    · change (w.link k).1=_ ∨ (w.link k).1=_
      rcases eq with h|h <;>rw [h] <;>simp
    intro z mz e
    have ne:=rev z (D.symm ▸ mz) _ col
    change z=(w.link k).1
    rcases eq with h|h <;> rw [h] at ne ⊢ <;> dsimp at ne ⊢ <;> omega
  rw [E,E']
  apply removeMap mk nd nc
  · change (w.link k).2=_ ∨ (w.link k).2=_
    rcases eq with h|h <;>rw [h] <;>simp
  intro z mz e
  have ne:=rev _ row z (E.symm ▸ mz)
  change z=(w.link k).2
  rcases eq with h|h <;> rw [h] at ne ⊢ <;> dsimp at ne ⊢ <;> omega

#print axioms removeMap
#print axioms shrinkRun
end PortStrips.Recede
