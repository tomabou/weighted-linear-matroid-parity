import PortLogicalTransaction
import PortRoster

/-!
Pivot replay alters the logical owner of a raw slot but never changes
the physical row/column class of the slot itself. Thus the persistent
class bank survives an arbitrary legal sequence, even when the peel
queue and the temporary bitmaps have already been overwritten.
-/
namespace PortRosterHold
open Lean.Grind PortChart PortChart.Logical
open PortSlotBijection (slot)
open PortLogicalTransaction (Step State)
open PortRoster (Frame Layout Encoded Shows Roster)
open FiveStore (Mat Store)
open PortPivot (pivot Bid)
open PortPrefix (Book)
open StencilPivotQueue (Pairs)
open ParityCode

variable {S : Labels} {i j n resume : Nat} {R C E rs : List Nat} {xs : Pairs}
  {F P : Type} [Field F] {A M : Mat F} {Q Q' : ParityInit.Table Nat F}

theorem one (h : Image A rs E n M S Q) (p : i∈Q.B) (q : j∈Q.N) :
    let S' := switchAll S (S i).slot (S j).slot
    (Q.B.map (slot S)).Perm ((pivot Q i j).B.map (slot S')) ∧
    (Q.N.map (slot S)).Perm ((pivot Q i j).N.map (slot S')) := by
  let S' := switchAll S (S i).slot (S j).slot
  dsimp only
  constructor
  · refine ((List.perm_cons_erase p).map (slot S)).trans ?_
    have t : slot S' j=slot S i := by have eq := congrArg Position.slot (h.inRow q (S i).slot); exact eq
    have k : (Q.B.erase i).map (slot S')=(Q.B.erase i).map (slot S) := by
      apply List.map_congr_left
      intro a ha
      obtain ⟨ne,live⟩ := h.split.1.mem_erase_iff.mp ha
      exact congrArg Position.slot (h.offRow (b:=(S j).slot) p live ne)
    change (i::Q.B.erase i).map (slot S) |>.Perm ((j::Q.B.erase i).map (slot S'))
    rw [List.map_cons,List.map_cons,t,k]
  refine ((List.perm_cons_erase q).map (slot S)).trans ?_
  have t : slot S' i=slot S j := by have eq := congrArg Position.slot (h.inCol p (S j).slot); exact eq
  have k : (Q.N.erase j).map (slot S')=(Q.N.erase j).map (slot S) := by
    apply List.map_congr_left
    intro a ha
    obtain ⟨ne,live⟩ := h.split.2.mem_erase_iff.mp ha
    exact congrArg Position.slot (h.offCol (a:=(S i).slot) q live ne)
  change (j::Q.N.erase j).map (slot S) |>.Perm ((i::Q.N.erase j).map (slot S'))
  rw [List.map_cons,List.map_cons,t,k]

theorem sides (h : Image A rs E n M S Q) (p : Path S Q xs Q') :
    (Q.B.map (slot S)).Perm (Q'.B.map (slot (travel S xs))) ∧
    (Q.N.map (slot S)).Perm (Q'.N.map (slot (travel S xs))) := by
  induction p generalizing M with
  | nil => exact ⟨List.Perm.refl _,List.Perm.refl _⟩
  | cons row col nz tail ih =>
    have a := one h row col
    have b := ih (h.advance row col nz)
    exact ⟨a.1.trans b.1,a.2.trans b.2⟩

variable [DecidableEq F] {x y : Ctrl F P} {t : TensorBlocks.Table}
    {u : Input F P} {v : Book F P} {d : Bid} {s : Store F} {r : Roster}

theorem frame (h : State t u d S Q v s x) (lay : Layout t u x) (f : Frame t u x y) :
    State t u d S Q v s y := by
  have active := f.layout lay
  exact ⟨⟨⟨f.tracks h.chart.banks.tracked,f.manifest h.chart.banks.manifest,
      Nat.le_trans (Nat.le_add_right _ _) active.room⟩,f.buffer lay h.chart.buffer,
      h.chart.image⟩,h.safe,h.old,f.res.trans h.empty⟩

theorem hold (h : State t u d S Q v s x) (lay : Layout t u x) (data : Encoded t u r x)
    (all : Shows (64*u.n) r false (Q.B.map (slot S)) (Q.N.map (slot S)))
    (out : Step t u d S Q v s x R C xs resume Q' y) :
    Layout t u y ∧ Encoded t u r y ∧
    Shows (64*u.n) r false (Q'.B.map (slot (travel S xs))) (Q'.N.map (slot (travel S xs))) := by
  obtain ⟨row,col⟩ := sides h.chart.image out.path
  refine ⟨⟨out.output.buffer.live.dim,out.output.banks.manifest.pairs,lay.small,
    Nat.le_trans lay.room out.output.base⟩,?_,all.reorder row col⟩
  intro i hi
  exact (out.output.caller _ (Nat.le_add_right _ _)
    (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) lay.room)).trans (data i hi)

#print axioms one
#print axioms sides
#print axioms frame
#print axioms hold
end PortRosterHold
