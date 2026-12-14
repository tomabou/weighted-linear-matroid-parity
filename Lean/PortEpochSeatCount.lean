import PortOwnerCircuit
/-! Every actual itinerary label consumes a different physical even-seat scan. The proof does not require an injective numbering of historical aliases. -/
namespace PortOwnerView
open Lean.Grind ParityCode ParityPrice ParityMachine
open ForestLine.Executable (Book Desk Frontline Shelf)
open PortChart.Exit (Books Network)
open PortBill (physical)
open TensorBlocks (Table)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {R N k i j l : Nat}
  {a d a₁ d₁ : Desk F P} {ms ds ms₁ ds₁ : Nat→Option Nat} {x y : Ctrl F P}
  {w v : Books P}


open PortChart.Exit (Ports Plain Station graph Topology)
open PortChart.Exit.Reopen (Shell bud tip headKey block marker cabin cabin_iff Top)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open PortChart.Exit.Station (forgetKey)
open ParityConnectGate (Below Laminar)
variable {V C p : Nat} {g g₁ : Shelf F} {s : Frontline F P}
variable [Field F] [DecidableEq F]


open ParityLayout ParityPeelPass ParityBud ParityBridge
open PortChart.Exit.Reopen (injection)
open PortChart.Exit.Chronicle (Names)
variable [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P} {label : Nat→Nat}

private theorem assignLength (e : Nat→Nat→Prop)
    (single : ∀ i r s, e i r → e i s → r=s)
    {L S : List Nat} (nd : L.Nodup) (uses : ∀r∈L, ∃i∈S,e i r) : L.length≤S.length := by
  induction L generalizing S with
  | nil => exact Nat.zero_le _
  | cons r L ih =>
    obtain ⟨off,uniq⟩:=List.nodup_cons.mp nd
    obtain ⟨i,m,p⟩:=uses _ List.mem_cons_self
    obtain ⟨A,B,rfl⟩:=List.append_of_mem m
    have next : ∀a∈L,∃j∈A++B,e j a := by
      intro a ma
      obtain ⟨j,mj,h⟩:=uses a (List.mem_cons_of_mem _ ma)
      have split := List.mem_append.mp mj
      refine ⟨j,List.mem_append.mpr ?_,h⟩
      rcases split with l|l
      · exact .inl l
      rcases List.mem_cons.mp l with rfl|l
      · exact False.elim (off ((single _ _ _ h p) ▸ ma))
      exact .inr l
    have hi:=ih uniq next
    simp only [List.length_append,List.length_cons] at hi ⊢
    omega

private theorem loc (h : Station sc u s w) (mi : i∈w.cs) :
    (w.link i).1∈s.desk.shelf.D ∧ (w.link i).2∈s.desk.shelf.E := by
  have m : w.link i∈w.ds := List.mem_map_of_mem mi
  rw [h.escrow.layout.1,h.escrow.layout.2]
  exact ⟨List.mem_map_of_mem m,List.mem_map_of_mem m⟩

private theorem shared (h : Station sc u s w) (mi : i∈w.cs) (mj : j∈w.cs)
    (share : ((w.link i).1=(w.link j).1 ∨ (w.link i).1=(w.link j).2) ∨
             ((w.link i).2=(w.link j).1 ∨ (w.link i).2=(w.link j).2)) : i=j := by
  let g:=s.desk.shelf
  have nd := (grouping g.B g.N g.D g.E).nodup_iff.mp h.armed.ready.table.sparse.1
  obtain ⟨rd,cd,ne⟩ := List.nodup_append.mp (List.nodup_append.mp nd).2.1
  have rm := loc h mi
  have rn := loc h mj
  change s.desk.shelf.D.Nodup at rd
  change s.desk.shelf.E.Nodup at cd
  rw [h.escrow.layout.1,dr,Books.ds,List.map_map] at rd
  rw [h.escrow.layout.2,dc,Books.ds,List.map_map] at cd
  rcases share with (e|e)|(e|e)
  · exact injection rd mi mj e
  · exact False.elim (ne _ rm.1 _ rn.2 e)
  · exact False.elim (ne _ rn.1 _ rm.2 e.symm)
  exact injection cd mi mj e

private theorem outside (h : Station sc u s w) (m : i∈ends (graph u)) (mk : k∈w.cs) :
    i≠tip w k ∧ i≠bud w k := by
  let g:=s.desk.shelf
  have nd := (grouping g.B g.N g.D g.E).nodup_iff.mp h.armed.ready.table.sparse.1
  have no := (List.nodup_append.mp nd).2.2 i (h.armed.ready.table.part.subset m)
  have a := no _ (List.mem_append_left _ (loc h mk).1)
  have b := no _ (List.mem_append_right _ (loc h mk).2)
  unfold tip bud
  split <;>exact ⟨by omega,by omega⟩

private def nameOf (w : Books P) (label row:Nat→Nat) (i a : Nat) : Prop :=
  (row i=0 ∧ i/2=a) ∨ ∃j∈w.cs,row i=1+bud w j ∧ label j=a

private theorem uniqueName (h : Station sc u s w) (label row : Nat→Nat)
    (i a b : Nat) (p : nameOf w label row i a) (r : nameOf w label row i b) : a=b := by
  rcases p with ⟨p,e⟩|⟨j,mj,p,e⟩ <;>rcases r with ⟨r,f⟩|⟨l,ml,r,f⟩
  · exact e.symm.trans f
  · omega
  · omega
  have dj := direction w j
  have dl := direction w l
  have same:=shared h mj ml (by omega)
  exact e.symm.trans ((congrArg label same).trans f)

theorem seatCount (h : Station sc u s w) (mk:k∈w.cs) (q:Paired w) (_even:u.m%2=0)
    (bound:∀i∈s.desk.shelf.axes,i<N) (floor:Floor x N R V w)
    (L:List Nat) (nd:L.Nodup) (labels:∀y∈L,Names u w label k y) :
    L.length≤(seats N w k (readAt x N V w k)).length := by
  let row:=readAt x N V w k
  refine assignLength (nameOf w label row) (uniqueName h label row) nd ?_
  intro y my
  rcases labels _ my with ⟨⟨real,on⟩,off⟩|⟨j,c,rfl⟩
  · have hi:=bound _ (h.escrow.loc.scope k mk _ on)
    have z : row (2*y)=0 := by
      apply Classical.byContradiction
      intro nonzero
      obtain ⟨j,c,m⟩:=(floor.cells _ mk _ hi).origin nonzero
      rcases cabin_iff.mp m with m|m
      · rw [off _ c] at m
        contradiction
      exact (outside h real c.key).2 m
    refine ⟨2*y,?_,.inl ⟨z,by omega⟩⟩
    rw [seats,List.mem_filter,List.mem_range,selected,decide_eq_true_eq]
    exact ⟨hi,by omega,(outside h real mk).1,on,.inl z⟩
  let i:=2*(bud w j/2)
  have dj : i=(w.link j).1 ∨ i=(w.link j).2 := q.head c.key (direction w j)
  have side := h.escrow.toNetwork.axes c.key
  have hi : i<N := by
    rcases dj with e|e
    · exact bound _ (e.symm ▸ side.1)
    exact bound _ (e.symm ▸ side.2)
  have notTip : i≠tip w k := by
    intro eq
    apply c.ne
    apply shared h c.key mk
    unfold tip at eq
    split at eq <;>omega
  have diff:=(h.escrow.own _ c.key _ c.key).mpr rfl
  have bit : w.sets j (tip w j)=true := by
    unfold tip
    split <;>grind
  have on : w.sets k i=true := by
    have high:=c.below _ bit
    have eq : w.sets k (w.link j).1=w.sets k (w.link j).2 :=
      Classical.byContradiction fun e=>c.ne ((h.escrow.own _ mk _ c.key).mp e).symm
    unfold tip at high
    split at high <;>rcases dj with e|e <;>rw [e] <;>grind
  have inside : cabin w j i=true := by
    apply cabin_iff.mpr
    unfold tip at bit
    unfold bud
    split <;>grind
  have value : row i=1+bud w j := (floor.cells _ mk _ hi).hit j c inside
  refine ⟨i,?_,.inr ⟨j,c.key,value,rfl⟩⟩
  rw [seats,List.mem_filter,List.mem_range,selected,decide_eq_true_eq]
  change i<N ∧ i%2=0 ∧ i≠tip w k ∧ w.sets k i=true ∧ (row i=0 ∨ row i=1+i ∨ row i=2+i)
  exact ⟨hi,by omega,notTip,on,by omega⟩

#print axioms seatCount
end PortOwnerView
