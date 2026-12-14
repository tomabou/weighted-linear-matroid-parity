import PortRecordExterior
import PortClassBits

/-! The raw positive labels, unlike the four receiver arrays, are
*not* sorted by height. Their retained order is the exact stable
subsequence of the task's axis; direct and indirect lanes can therefore
be issued at adjacent leaves for each of them. -/
namespace PortRecordStart
open Lean.Grind ParityCode
open FiveScan (Task high)
open PortRecordBank (labels chosen)
open PortLaunch.Records (ptr)
open PortRecordScale (Source)
open PeelArray (Block)

variable {F P : Type} {x y : Ctrl F P} {z : Task Nat Nat P F}
  {n p : Nat} {R C : List Nat}

def senders (z : Task Nat Nat P F) := z.xs.filter (high z)

theorem sendersEq (axes : z.xs=R++C) (pos : ∀ i,z.g.pos i=decide (i∈R))
    (distinct : (R++C).Nodup) :
    senders z=labels z true true++labels z true false := by
  have apart := (List.nodup_append.mp distinct).2.2
  have rows : R.filter (chosen z true true)=R.filter (high z) := by
    apply List.filter_congr
    intro i h
    cases q : z.g.role i <;> simp [chosen,high,pos,h,q]
  have cols : C.filter (chosen z true false)=C.filter (high z) := by
    apply List.filter_congr
    intro i h
    have off : i∉R := fun m => apart _ m _ h rfl
    cases q : z.g.role i <;> simp [chosen,high,pos,off,q]
  have noRows : C.filter (chosen z true true)=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro i h
    have off : i∉R := fun m => apart _ m _ h rfl
    simp [chosen,pos,off]
  have noCols : R.filter (chosen z true false)=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro i h
    simp [chosen,pos,h]
  simp only [senders,labels,axes,List.filter_append,rows,cols,noRows,noCols,
    List.nil_append,List.append_nil]

theorem liftedSenders (p : Nat) (z : Task Nat Nat P F) :
    senders (PortScanLift.task p z)=(senders z).map (ptr p) := by
  rw [senders,senders]
  change (z.xs.map (ptr p)).filter _=_
  rw [List.filter_map]
  congr 2
  funext i
  simp only [high,PortScanLift.task,Function.comp_apply,PortScanLift.name]

structure Sources (x : Ctrl F P) (n : Nat) (z : Task Nat Nat P' F) : Prop where
  pr : Source x n 27 28 (labels z true true)
  pc : Source x n 29 30 (labels z true false)
  ir : Source x n 31 32 (labels z false true)
  ic : Source x n 33 34 (labels z false false)
  link : x.index 28=x.index 29
  split : senders z=labels z true true++labels z true false

structure Issued (x : Ctrl F P) (q : Nat) (z : Task Nat Nat P' F) : Prop where
  low : 100≤x.index 27
  high : x.index 30≤q
  rows : Block x.index (x.index 27) (labels z true true)
  cols : Block x.index (x.index 29) (labels z true false)
  data : Block x.index (x.index 27) (senders z)
  link : x.index 28=x.index 29
  mid : x.index 27+(labels z true true).length=x.index 28
  stop : x.index 29+(labels z true false).length=x.index 30
  count : x.index 27+(senders z).length=x.index 30

variable {P' : Type} {v : Task Nat Nat P' F}

theorem Sources.issued (a : Sources x n v) (b : PortRecordBank.Fixed (x.index 97) x y) :
    Issued y (x.index 97) v := by
  have lo := a.pr.low
  have hi := a.pc.high
  have first := a.pr.length
  have second := a.pc.length
  have middle := a.link
  have low (i) (h : i<58) := b.keep i (.inl h)
  have rows : Block y.index (x.index 27) (labels v true true) :=
    a.pr.block.copy (fun _ _ _ => b.keep _ (.inr (by omega)))
  have cols : Block y.index (x.index 29) (labels v true false) :=
    a.pc.block.copy (fun _ _ _ => b.keep _ (.inr (by omega)))
  have data : Block y.index (x.index 27) (senders v) := by
    rw [a.split]
    exact rows.join (by rw [first,middle];exact cols)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp only [low 27 (by decide),low 28 (by decide),low 29 (by decide),
    low 30 (by decide)]
  · exact lo
  · exact hi
  · exact rows
  · exact cols
  · exact data
  · exact middle
  · exact first
  · exact second
  rw [a.split,List.length_append,←Nat.add_assoc,first,middle,second]

#print axioms sendersEq
#print axioms liftedSenders
#print axioms Sources.issued

end PortRecordStart
