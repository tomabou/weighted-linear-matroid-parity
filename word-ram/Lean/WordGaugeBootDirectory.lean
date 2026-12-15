import WordGaugeBootRead
namespace WordRAM.Native.Pane.Boot
open Ordinary Probe ParityCode Lean.Grind ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span nonbasis)
open WordRelative.Source WordOrbit.Packed WordOrbit.Address
open RollCode (Tape)
open PortBill (physical)
open PortPivot PortEvent SinglePortStart
open ParityPriceDigits (count)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7400
variable {F P : Type} [Field F] [DecidableEq F]
  {u : Input F P} {x y : Sheet F P} {T : TensorBlocks.Table}
  {b D N n t i j z k p m l h c a q r : Nat} {d : Bid} {X Y Z : Tape F}
  {S : FiveStore.Store F}

open StencilCode
open RollCode (setI)
variable {xs ys : Entries} {v e o w : Nat}

variable {s : Frontline F P} {B C : List Nat}
theorem projection (B C : List Nat) :
    (seq B 0 ++ seq C 1).map Prod.fst=B++C := by simp [seq,List.map_map,Function.comp_def]
theorem side (m : i ∈ B++C) :
    (i,if i∈B then 0 else 1) ∈ seq B 0 ++ seq C 1 := by
  split
  next h=>exact List.mem_append_left _ (List.mem_map.mpr ⟨_,h,rfl⟩)
  next h=>exact List.mem_append_right _ (List.mem_map.mpr ⟨_,(List.mem_append.mp m).resolve_left h,rfl⟩)

theorem Wrote.directory (w : Wrote D N 0 (seq B 0 ++ seq C 1) X Y)
    (x : Start D N X) (hi : D+16*N≤n) (cap : Small b n)
    (slots : ∀i,i<N→X.ix (address D N i+2)=if i<t then i else N+1)
    (lim : t≤N) (row : s.desk.shelf.rows=B) (col : s.desk.shelf.cols=C)
    (nd : s.desk.shelf.axes.Nodup) (len : s.desk.shelf.axes.length≤N)
    (live : ∀i,i∈s.desk.shelf.axes ↔ i<t) (block : ∀i∈s.desk.shelf.axes,s.desk.s.g.block i=i/2) :
    Directory b n D N Y s _root_.id := by
  have lo:=x.low
  have axes : s.desk.shelf.axes=B++C:=by rw [←row,←col];rfl
  have list := (projection B C).trans axes.symm
  have ft : fitsAt N 0 (seq B 0 ++ seq C 1) := by
    constructor
    · rw [←list,List.length_map] at len;omega
    intro p m
    have l:=List.mem_map_of_mem (f:=Prod.fst) m
    rw [list,live] at l
    omega
  have old (i : Nat) (lt : i<N) :
      Y.ix (Pane.key D N i)=address D N i ∧
      Y.ix (address D N i+2)=if i<t then i else N+1 := by
    rw [w.out _ (by unfold Pane.key;omega),w.out _ (by unfold address;omega),
      (fill_pres ft lt).1,(fill_pres ft lt).2,x.slot i lt,slots i lt]
    exact ⟨rfl,rfl⟩
  refine ⟨lo,hi,cap,?_,?_,?_,?_⟩
  · intro i m
    have lt:=(live i).mp m
    have bound : address D N i+2≤n:=by unfold address;omega
    obtain ⟨k,r⟩:=fill_addr (D:=D) (f:=X.ix) ft (by rw [list];exact nd) (side (i:=i) (B:=B) (C:=C) (by rw [←axes];exact m))
    refine ⟨by unfold address;omega,bound,cap.down bound,?_,?_,?_,by change i≤n;omega⟩
    · change Y.ix (address D N i)=_
      rw [w.out _ (by unfold address;omega),block i m,k]
    · change Y.ix (address D N i+1)=0 ↔ _
      rw [w.out _ (by unfold address;omega),r,row]
      split <;> grind
    change Y.ix (address D N i+2)=i
    simp [(old i (by omega)).2,lt]
  · intro z hz inactive
    have ne : ¬z<t:=fun l=>inactive ⟨z,(live z).mpr l,rfl⟩
    simp [(old z hz).2,ne]
  · exact fun i m=>(old i (Nat.lt_of_lt_of_le ((live i).mp m) lim)).1
  intro j i m
  rw [w.out _ (by unfold Pane.order;omega)]
  simpa only [Nat.zero_add,_root_.id] using
    fill_tab (D:=D) (f:=X.ix) (i:=i) (k:=j) ft (by rw [list];exact m)

#print axioms Wrote.directory
end WordRAM.Native.Pane.Boot
