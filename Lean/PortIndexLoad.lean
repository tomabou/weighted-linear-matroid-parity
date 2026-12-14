import PortIndexBranch

/-! Load a physical cursor node and classify it with the actual current
block tag of its endpoint record. All comparison inputs come from RAM. -/
namespace PortIndexLoad
open Lean.Grind PortChart ParityCode ParityMachine
open FiveScanIndex (Tree same)
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

def load : List Atom :=
  [.mov 94 91,.get 61 94,.inc 94,.get 62 94,.inc 94,.get 63 94,.get 89 62]
def classify : Cmd := block load ;;ₚ PortIndexNode.child 61 88 ;;ₚ PortIndexBranch.select

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {x y : Ctrl F P}

structure Record (x y : Ctrl F P) : Prop where
  lc : y.index 61=x.index (x.index 91)
  item : y.index 62=x.index (x.index 91+1)
  rc : y.index 63=x.index (x.index 91+2)
  tag : y.index 89=x.index (x.index (x.index 91+1))
  keep : ∀ i, i≠94 → i≠61 → i≠62 → i≠63 → i≠89 → y.index i=x.index i
  values : y.value=x.value
  field : y.field=x.field
  res : y.result=x.result

theorem loaded (ptr : 100≤x.index 91) (key : 100≤x.index (x.index 91+1)) :
    Record x (after sc x load) := by
  have s (j i : Nat) (lo : i<100) : x.index 91+j≠i := by omega
  have p (i : Nat) (lo : i<100) : x.index 91≠i := by omega
  have q (i : Nat) (lo : i<100) : x.index (x.index 91+1)≠i := by omega
  have add₂ : x.index 91+1+1=x.index 91+2 := by omega
  refine ⟨?_,?_,?_,?_,?_,rfl,rfl,rfl⟩
  all_goals try intro i i94 i61 i62 i63 i89
  all_goals simp [load,after,act,setI,put,add₂,p 94 (by decide),p 61 (by decide),p 62 (by decide),
    s 1 94 (by decide),s 1 61 (by decide),s 2 94 (by decide),s 2 61 (by decide),s 2 62 (by decide),
    q 94 (by decide),q 61 (by decide),q 62 (by decide),q 63 (by decide), *]

theorem physical (k e : Nat) (l : Tree Nat Nat)
    (ptr : 100≤x.index 91) (key : 100≤x.index (x.index 91+1))
    (z : x.index 65=0) (fr : x.index 64=k+1)
    (tag : x.index (x.index (x.index 91+1))=e+1)
    (cl : PortIndexNode.HasChild (after sc x load) 61 l) :
    ∃ y, Runs sc u classify x y 20 ∧
      y.index 92=(if same k l then if e=k then 1 else 2 else 0) ∧
      y.index 61=x.index (x.index 91) ∧
      y.index 62=x.index (x.index 91+1) ∧
      y.index 63=x.index (x.index 91+2) ∧
      y.value=x.value ∧ y.field=x.field ∧ y.result=x.result ∧
      (∀ i, i∉[61,62,63,88,89,90,92,94] → y.index i=x.index i) := by
  let a := after sc x load
  have h : Record x a := loaded ptr key
  have zₐ : a.index 65=0 := (h.keep 65 (by decide) (by decide) (by decide) (by decide) (by decide)).trans z
  have kₐ : a.index 64=k+1 := (h.keep 64 (by decide) (by decide) (by decide) (by decide) (by decide)).trans fr
  obtain ⟨b,run,bits⟩ := PortIndexNode.childRun (sc:=sc) (u:=u) (x:=a) (src:=61) (out:=88) zₐ cl.room
  have lo := bits.got.trans (cl.value kₐ)
  obtain ⟨c,read,out,keep,cv,cf,cr⟩ := PortIndexBranch.physical (sc:=sc) (u:=u) (x:=b) k e l
    ((bits.index 64 (by decide) (by decide)).trans kₐ) lo
    ((bits.index 89 (by decide) (by decide)).trans (h.tag.trans tag))
  refine ⟨c,(straight sc u x load).seq (run.seq read),out,?_,?_,?_,
    cv.trans (bits.val.trans h.values),cf.trans (bits.field.trans h.field),
    cr.trans (bits.result.trans h.res),?_⟩
  · exact (keep 61 (by decide)).trans ((bits.index 61 (by decide) (by decide)).trans h.lc)
  · exact (keep 62 (by decide)).trans ((bits.index 62 (by decide) (by decide)).trans h.item)
  · exact (keep 63 (by decide)).trans ((bits.index 63 (by decide) (by decide)).trans h.rc)

  · intro i absent
    simp only [List.mem_cons,List.not_mem_nil,or_false,_root_.not_or] at absent
    exact (keep i (by grind only)).trans ((bits.index i (by grind only) (by grind only)).trans
      (h.keep i (by grind only) (by grind only) (by grind only) (by grind only) (by grind only)))

#print axioms physical
end PortIndexLoad
