import WordAfterCutCycle
namespace WordRAM.Native.Pane.AfterCut
open WordAudit.Foreign.Weave
open WordAudit.Foreign.Weave.Refresh
open Lean.Grind ParityCode ForestLine.Executable
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400
set_option linter.unusedSectionVars false

variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F]
  {s t v:Slots} {D N top h j r c a d i:Nat} {y:Frontline F P} {name:Nat→Nat} {hot:Bool}

/-- Information in the updated roster, excluding block numbers: these are
filled by a separate, actual logarithmic-time walk on the new order. -/
structure Ready (s:Slots) (D N:Nat) (y:Frontline F P) (name:Nat→Nat):Prop where
  lo:26<D
  size:∀i∈y.desk.shelf.axes,i<N ∧ name i<N
  len:y.desk.shelf.axes.length≤N
  distinct:∀i∈y.desk.shelf.axes,∀j∈y.desk.shelf.axes,name i=name j→i=j
  cursor:s 21=D+15*N
  finish:s 26=D+15*N+y.desk.shelf.axes.length
  order:∀j i,y.desk.shelf.axes[j]?=some i→s (order D N j)=address D N (name i)
  side:∀i∈y.desk.shelf.axes,s (address D N (name i)+1)=0 ↔ i∈y.desk.shelf.rows
  slot:∀i∈y.desk.shelf.axes,s (address D N (name i)+2)=name i
  ptr:∀i∈y.desk.shelf.axes,s (key D N i)=address D N (name i)
  absent:∀i<N,¬live y name i→s (address D N i+2)=N+1

structure Setup (s:Slots) (D N top a d r c:Nat) (hot:Bool):Prop where
  dim:s 1=N
  retiredRow:s 17=address D N a
  retiredCol:s 18=address D N d
  mark:s 24=D+14*N
  first:s 19=if hot then address D N top else D+14*N
  second:hot=true→s 20=address D N (top+1)
  keyRow:hot=true→s 12=key D N r
  keyCol:hot=true→s 13=key D N c
  old:hot=true→s 14=top

structure Scheme (s:Slots) (D N top a d r c:Nat) (hot:Bool)
    (y:Frontline F P) (name:Nat→Nat):Prop where
  lo:26<D
  row:a<top
  col:d<top
  topBound:top≤N
  freshBound:hot=true→top+1<N ∧ r<N ∧ c<N ∧ r≠c
  size:∀i∈y.desk.shelf.axes,i<N ∧ name i<N
  len:y.desk.shelf.axes.length≤N
  distinct:∀i∈y.desk.shelf.axes,∀j∈y.desk.shelf.axes,name i=name j→i=j
  cursor:s 21=D+15*N
  finish:s 26=D+15*N+y.desk.shelf.axes.length
  order:∀j i,y.desk.shelf.axes[j]?=some i→s (order D N j)=address D N (name i)
  fresh:hot=true→ r∈y.desk.shelf.axes ∧ c∈y.desk.shelf.axes ∧ name r=top ∧ name c=top+1 ∧
    r∈y.desk.shelf.rows ∧ c∉y.desk.shelf.rows
  old:∀i∈y.desk.shelf.axes,(hot=true∧(i=r∨i=c)) ∨
    (name i<top ∧ name i≠a ∧ name i≠d ∧ (s (address D N (name i)+1)=0 ↔ i∈y.desk.shelf.rows) ∧
      s (address D N (name i)+2)=name i ∧ s (key D N i)=address D N (name i))
  absent:∀i<N,¬live y name i→i=a ∨ i=d ∨ s (address D N i+2)=N+1

def patch:Plot:=eraseBoth ⋈ₛ .test 24 19 (clear 22) attach

structure Edited (s t:Slots) (D N top a d r c:Nat) (hot:Bool):Prop where
  deadRow:t (address D N a+2)=N+1
  deadCol:t (address D N d+2)=N+1
  new:hot=true→
    t (key D N r)=address D N top ∧ t (key D N c)=address D N (top+1) ∧
    t (address D N top+1)=0 ∧ t (address D N (top+1)+1)=1 ∧
    t (address D N top+2)=top ∧ t (address D N (top+1)+2)=top+1
  frame:∀i,i≠14→i≠22→i≠23→i≠address D N a+2→i≠address D N d+2→
    (hot=true→i≠key D N r ∧ i≠key D N c ∧ i≠address D N top+1 ∧ i≠address D N top+2 ∧
      i≠address D N (top+1)+1 ∧ i≠address D N (top+1)+2)→t i=s i

theorem applyPatch (m:Setup s D N top a d r c hot)
    (q:Scheme s D N top a d r c hot y name):
    ∃t,Paint patch s t 27 ∧ Edited s t D N top a d r c hot:=by
  have l:=q.lo
  have x:=q.row
  have z:=q.col
  obtain ⟨v,run,d₁,d₂,f⟩:=eraseBothRun m.dim m.retiredRow m.retiredCol (by unfold address;omega)
    (by unfold address;omega)
  have keep (i:Nat) (hi:i≤21∨i=24):v i=s i:=f i (by omega) (by omega)
    (by unfold address;omega) (by unfold address;omega)
  have mk := (keep 24 (by decide)).trans m.mark
  have k:= (keep 19 (by decide)).trans m.first
  cases hot with
  | false =>
    let t:=WordAudit.Foreign.Weave.write v 22 0
    have u:Paint (clear 22) v t 1:=.act _ _
    have p:Paint (.test 24 19 (clear 22) attach) v t 2:=.branch_yes (by simp [k,mk]) u
    refine ⟨t,(run.join p).le (by decide),?_,?_,by simp,?_⟩
    · simpa [t,WordAudit.Foreign.Weave.write,show address D N a+2≠22 by unfold address;omega] using d₁
    · simpa [t,WordAudit.Foreign.Weave.write,show address D N d+2≠22 by unfold address;omega] using d₂
    intro i _ b c j k _
    simp [t,WordAudit.Foreign.Weave.write,b,f i b c j k]
  | true =>
    obtain ⟨sz,u,w,ne⟩:=q.freshBound rfl
    have row:v 19=address D N top:=k
    obtain ⟨t,draw,hold⟩:=attachRun row
      ((keep 20 (by decide)).trans (m.second rfl))
      ((keep 12 (by decide)).trans (m.keyRow rfl))
      ((keep 13 (by decide)).trans (m.keyCol rfl))
      ((keep 14 (by decide)).trans (m.old rfl))
      (by unfold address;omega) (by unfold address;omega)
      (by unfold address key;omega) (by unfold address key;omega) (by unfold key;omega)
    have p:Paint (.test 24 19 (clear 22) attach) v t 17:=.branch_no
      (by rw [row,mk];unfold address;omega) draw
    refine ⟨t,run.join p,?_,?_,fun _=>⟨hold.rowPtr,hold.colPtr,hold.rowSide,hold.colSide,hold.rowSlot,hold.colSlot⟩,?_⟩
    · refine (hold.frame _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).trans d₁
      all_goals simp only [key,address]; omega
    · refine (hold.frame _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).trans d₂
      all_goals simp only [key,address]; omega
    intro i t₁ t₂ t₃ t₄ t₅ h
    obtain ⟨g₁,g₂,g₃,g₄,g₅,g₆⟩:=h rfl
    exact (hold.frame _ t₁ t₂ t₃ g₁ g₂ g₃ g₄ g₅ g₆).trans (f _ t₂ t₃ t₄ t₅)

#print axioms applyPatch
end WordRAM.Native.Pane.AfterCut
