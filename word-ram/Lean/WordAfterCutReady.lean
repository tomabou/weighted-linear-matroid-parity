import WordAfterCutPlace
namespace WordRAM.Native.Pane.AfterCut
open WordAudit.Foreign.Weave
open WordAudit.Foreign.Weave.Refresh
open Lean.Grind ParityCode ForestLine.Executable
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400
set_option linter.unusedSectionVars false

variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F]
  {s t v:Slots} {D N top h j r c a d i:Nat} {y:Frontline F P} {name:Nat→Nat} {hot:Bool}

theorem Edited.keep (e:Edited s t D N top a d r c hot) (q:Scheme s D N top a d r c hot y name)
    (i:Nat) (work:i≠14) (work₁:i≠22) (work₂:i≠23)
    (outside:i<D+11*N ∨ D+15*N≤i):t i=s i:=by
  have ha:=q.row;have hd:=q.col;have hx:=q.topBound
  refine e.frame i work work₁ work₂ (by unfold address;omega) (by unfold address;omega) ?_
  intro on
  obtain ⟨sz,j,k,_⟩:=q.freshBound on
  unfold key address
  omega

theorem Edited.rowAt (e:Edited s t D N top a d r c hot) (q:Scheme s D N top a d r c hot y name)
    (m:i∈y.desk.shelf.axes):
    (t (address D N (name i)+1)=0 ↔ i∈y.desk.shelf.rows) ∧
    t (address D N (name i)+2)=name i ∧ t (key D N i)=address D N (name i):=by
  have lo:=q.lo
  have ha:=q.row;have hd:=q.col;have hx:=q.topBound
  rcases q.old i m with ⟨on,same⟩|⟨lt,na,nd,side,slot,ptr⟩
  · obtain ⟨_,_,r₀,c₀,sr,sc⟩:=q.fresh on
    obtain ⟨pr,pc,orow,ocol,lr,lc⟩:=e.new on
    rcases same with rfl | rfl
    · rw [r₀];exact ⟨iff_of_true orow sr,lr,pr⟩
    rw [c₀];exact ⟨iff_of_false (by omega) sc,lc,pc⟩
  have same (j:Nat) (le:j=address D N (name i)+1 ∨ j=address D N (name i)+2 ∨ j=key D N i) :
      t j=s j:=by
    unfold address key at le
    refine e.frame _ (by omega) (by omega) (by omega) (by unfold address;omega) (by unfold address;omega) ?_
    intro on
    obtain ⟨_,_,r₀,c₀,_,_⟩:=q.fresh on
    have newSize:top+1<N:=(q.freshBound on).1
    have ir:i≠r:=by intro h;rw [h,r₀] at lt;omega
    have ic:i≠c:=by intro h;rw [h,c₀] at lt;omega
    unfold key address;omega
  rw [same _ (.inl rfl),same _ (.inr (.inl rfl)),same _ (.inr (.inr rfl))]
  exact ⟨side,slot,ptr⟩

theorem Edited.ready (e:Edited s t D N top a d r c hot) (q:Scheme s D N top a d r c hot y name):
    Ready t D N y name:=by
  have lo:=q.lo
  refine ⟨lo,q.size,q.len,q.distinct,?_,?_,?_,fun i m=>(e.rowAt q m).1,fun i m=>(e.rowAt q m).2.1,
    fun i m=>(e.rowAt q m).2.2,?_⟩
  · exact (e.keep q _ (by decide) (by decide) (by decide) (by omega)).trans q.cursor
  · exact (e.keep q _ (by decide) (by decide) (by decide) (by omega)).trans q.finish
  · intro j i h
    exact (e.keep q _ (by unfold order;omega) (by unfold order;omega) (by unfold order;omega)
      (by unfold order;omega)).trans (q.order _ _ h)
  intro i sz out
  by_cases row:i=a
  · exact row.symm ▸ e.deadRow
  by_cases col:i=d
  · exact col.symm ▸ e.deadCol
  have eq: s (address D N i+2)=N+1:=((q.absent _ sz out).resolve_left row).resolve_left col
  refine (e.frame _ ?_ ?_ ?_ ?_ ?_ ?_).trans eq
  all_goals try unfold address;omega
  intro on
  obtain ⟨rm,cm,r₀,c₀,_,_⟩:=q.fresh on
  have small:=q.freshBound on
  have ir:i≠top:=fun h=>out ⟨_,rm,r₀.trans h.symm⟩
  have ic:i≠top+1:=fun h=>out ⟨_,cm,c₀.trans h.symm⟩
  simp only [key,address]
  omega

theorem patched (m:Setup s D N top a d r c hot)
    (q:Scheme s D N top a d r c hot y name):
    ∃t,Paint patch s t 27 ∧ Ready t D N y name ∧
      ∀i,i≠14→i≠22→i≠23→(i<D+11*N ∨ D+15*N≤i)→t i=s i:=by
  obtain ⟨t,p,e⟩:=applyPatch m q
  exact ⟨t,p,e.ready q,e.keep q⟩

#print axioms patched
end WordRAM.Native.Pane.AfterCut
