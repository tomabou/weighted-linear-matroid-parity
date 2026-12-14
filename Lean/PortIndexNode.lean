import PortDeadlinePack
import FiveScanIndex
/-!
One persistent node for the physical cursor bank. A node has four index
words (left child pointer, label, right child pointer, common block).
Zero pointer is empty and zero block is mixed. Existing nodes are read
but never mutated; a new node is published at a reserved address.
-/
namespace PortIndexNode
open Lean.Grind PortChart ParityCode ParityMachine
open PortDeadlineWalk (words)
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

def yes (out : Nat) : Cmd := block [.mov out 64]
def fetch (src out : Nat) : List Atom :=
  [.mov 90 src,.inc 90,.inc 90,.inc 90,.get out 90]
def child (src out : Nat) : Cmd :=
  fork (.le src 65) (yes out) (block (fetch src out))
def drop : Cmd := block [.lit 64 0]
def decideTag : Cmd := equal 88 64 (equal 89 64 skip drop) drop
def program : Cmd :=
  child 61 88 ;;ₚ child 63 89 ;;ₚ decideTag ;;ₚ PortDeadlinePack.program

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {x y : Ctrl F P}

def agrees (x : Ctrl F P) (src : Nat) :=
  if x.index src=0 then x.index 64 else x.index (x.index src+3)

structure Loaded (x y : Ctrl F P) (src out : Nat) : Prop where
  got : y.index out=agrees x src
  index : ∀ i, i≠out → i≠90 → y.index i=x.index i
  val : y.value=x.value
  field : y.field=x.field
  result : y.result=x.result

theorem childRun {src out : Nat}
    (zero : x.index 65=0) (large : x.index src=0 ∨ 100≤x.index src) :
    ∃ y, Runs sc u (child src out) x y 7 ∧ Loaded x y src out := by
  have branch : test x (.le src 65) ↔ x.index src=0 := by simp [test,zero]
  by_cases eq : x.index src=0
  · let b := after sc x [.mov out 64]
    refine ⟨b,(Runs.yes (branch.mpr eq) (straight sc u x _) _).mono (by change 2≤7; decide),
      ⟨?_,?_,rfl,rfl,rfl⟩⟩
    · simp [b,after,act,setI,put,agrees,eq]
    · intro i h _
      simp [b,after,act,setI,put,h]
  · have hi : 100≤x.index src := large.resolve_left eq
    have safe : x.index src+3≠90 := by omega
    have shift : x.index src+1+1+1=x.index src+3 := by omega
    let b := after sc x (fetch src out)
    refine ⟨b,Runs.no (fun t => eq (branch.mp t)) (straight sc u x _) _,
      ⟨?_,?_,rfl,rfl,rfl⟩⟩
    · simp [b,fetch,after,act,setI,put,agrees,eq,shift,safe]
    · intro i h t
      simp [b,fetch,after,act,setI,put,h,t]


def selected (x : Ctrl F P) : Nat :=
  if x.index 88=x.index 64 ∧ x.index 89=x.index 64 then x.index 64 else 0

theorem tagRun :
    ∃ y, Runs sc u decideTag x y 6 ∧ y.index 64=selected x ∧
      (∀ i, i≠64 → y.index i=x.index i) ∧ y.value=x.value ∧ y.field=x.field ∧ y.result=x.result := by
  by_cases head : x.index 88=x.index 64
  · by_cases tail : x.index 89=x.index 64
    · refine ⟨x,(Runs.eq head (Runs.eq tail (Runs.skip sc u x) drop) drop).mono (by decide),
        by simp [selected,head,tail],fun _ _ => rfl,rfl,rfl,rfl⟩
    · refine ⟨setI x 64 0,Runs.eq head (Runs.ne tail (straight sc u x [.lit 64 0]) skip) drop,
        by simp [setI,put,selected,head,tail],?_,rfl,rfl,rfl⟩
      intro j no
      simp [setI,put,no]
  · refine ⟨setI x 64 0,(Runs.ne head (straight sc u x [.lit 64 0]) (equal 89 64 skip drop)).mono (by decide),
      by simp [setI,put,selected,head],?_,rfl,rfl,rfl⟩
    intro j no
    simp [setI,put,no]

theorem writeNode (dst : 100≤x.index 60) (zero : x.index 65=0)
    (left : x.index 61=0 ∨ 100≤x.index 61) (right : x.index 63=0 ∨ 100≤x.index 63) :
    ∃ y, Runs sc u program x y 37 ∧
      words y (x.index 60)=⟨x.index 61,x.index 62,x.index 63,
        if agrees x 61=x.index 64 ∧ agrees x 63=x.index 64 then x.index 64 else 0⟩ ∧
      y.index 60=x.index 60+4 ∧
      (∀ i, 100≤i → (i<x.index 60 ∨ x.index 60+4≤i) → y.index i=x.index i) ∧
      y.value=x.value ∧ y.field=x.field ∧ y.result=x.result ∧
      y.index 93=x.index 93 ∧ y.index 86=x.index 86 ∧ y.index 87=x.index 87 ∧ y.index 83=x.index 83 ∧
      (∀ i, i<100 → (i<60 ∨ 69<i) → i≠88 → i≠89 → i≠90 → y.index i=x.index i) := by
  obtain ⟨a,fa,ra⟩ := childRun (sc:=sc) (u:=u) (x:=x) (src:=61) (out:=88) zero left
  have eq (i : Nat) (no : i≠88) (nr : i≠90) : a.index i=x.index i := ra.index i no nr
  obtain ⟨b,fb,rb⟩ := childRun (sc:=sc) (u:=u) (x:=a) (src:=63) (out:=89)
    (by rwa [eq 65 (by decide) (by decide)]) (by rwa [eq 63 (by decide) (by decide)])
  have two (i : Nat) (nl : i≠88) (nr : i≠89) (ns : i≠90) : b.index i=x.index i :=
    (rb.index i nr ns).trans (ra.index i nl ns)
  have ah : agrees a 63=agrees x 63 := by
    unfold agrees
    rw [eq 63 (by decide) (by decide),eq 64 (by decide) (by decide)]
    by_cases z : x.index 63=0
    · simp [z]
    · have big := right.resolve_left z
      rw [eq _ (by omega) (by omega)]
  obtain ⟨c,fc,out,fix,v,f,r⟩ := tagRun (sc:=sc) (u:=u) (x:=b)
  have old (i : Nat) (n0 : i≠64) (n1 : i≠88) (n2 : i≠89) (n3 : i≠90) : c.index i=x.index i :=
    (fix i n0).trans (two i n1 n2 n3)
  have actual : c.index 64=
      if agrees x 61=x.index 64 ∧ agrees x 63=x.index 64 then x.index 64 else 0 := by
    rw [out,selected,two 64 (by decide) (by decide) (by decide),
      rb.got,ah,rb.index 88 (by decide) (by decide),ra.got]
  have addr : c.index 60=x.index 60 := old _ (by decide) (by decide) (by decide) (by decide)
  obtain ⟨y,fy,q,t,_,_,_,_,_,keep,yv,yf,yr,regs⟩ :=
    PortDeadlinePack.packed (sc:=sc) (u:=u) (x:=c) (by rwa [addr])
  refine ⟨y,fa.seq (fb.seq (fc.seq fy)),?_,t.trans (congrArg (·+4) addr),?_,
    yv.trans (v.trans (rb.val.trans ra.val)),yf.trans (f.trans (rb.field.trans ra.field)),
    yr.trans (r.trans (rb.result.trans ra.result)),
    (regs 93 (.inr (by decide))).trans (old _ (by decide) (by decide) (by decide) (by decide)),
    (regs 86 (.inr (by decide))).trans (old _ (by decide) (by decide) (by decide) (by decide)),
    (regs 87 (.inr (by decide))).trans (old _ (by decide) (by decide) (by decide) (by decide)),
    (regs 83 (.inr (by decide))).trans (old _ (by decide) (by decide) (by decide) (by decide)),?_⟩
  · rw [addr,old 61 (by decide) (by decide) (by decide) (by decide),
      old 62 (by decide) (by decide) (by decide) (by decide),
      old 63 (by decide) (by decide) (by decide) (by decide),actual] at q
    exact q
  · intro j lo out
    exact (keep j lo (addr.symm ▸ out)).trans (old j (by omega) (by omega) (by omega) (by omega))
  · intro j hi band a b q
    exact (regs j (by omega)).trans (old j (by omega) a b q)


open FiveScanIndex (Tree same join)

def word : Tree Nat Nat → Nat
  | .nil => 0
  | .node mark _ _ _ => (mark.map (·+1)).getD 0

def childWord (k : Nat) : Tree Nat Nat → Nat
  | .nil => k+1
  | .node m l x r => word (.node m l x r)

theorem childWord_exact (k : Nat) (tree : Tree Nat Nat) :
    childWord k tree=k+1 ↔ same k tree=true := by
  cases tree with
  | nil => simp [childWord,same]
  | node m l x r =>
    cases m <;> simp [childWord,word,same]

structure HasChild (x : Ctrl F P) (src : Nat) (t : Tree Nat Nat) : Prop where
  empty : x.index src=0 ↔ t=.nil
  room : x.index src=0 ∨ 100≤x.index src
  tag : x.index src≠0 → x.index (x.index src+3)=word t

theorem HasChild.value {x : Ctrl F P} {src : Nat} {t : Tree Nat Nat}
    (h : HasChild x src t) {k : Nat} (own : x.index 64=k+1) :
    agrees x src=childWord k t := by
  cases t with
  | nil =>
    have eq := h.empty.mpr rfl
    simp [agrees,eq,own,childWord]
  | node m l a r =>
    have ne : x.index src≠0 := fun e => by have bad := h.empty.mp e; cases bad
    simp [agrees,ne,h.tag ne,childWord]

theorem cached (blockOf : Nat → Nat) (l r : Tree Nat Nat) (item : Nat)
    (lo : 100≤x.index 60) (zero : x.index 65=0) (label : x.index 62=item)
    (tag : x.index 64=blockOf item+1) (hl : HasChild x 61 l) (hr : HasChild x 63 r) :
    ∃ y, Runs sc u program x y 37 ∧
      words y (x.index 60)=⟨x.index 61,item,x.index 63,word (join blockOf l item r)⟩ ∧
      y.index 60=x.index 60+4 ∧
      (∀ i, 100≤i → (i<x.index 60 ∨ x.index 60+4≤i) → y.index i=x.index i) ∧
      y.value=x.value ∧ y.field=x.field ∧ y.result=x.result ∧
      y.index 93=x.index 93 ∧ y.index 86=x.index 86 ∧ y.index 87=x.index 87 ∧ y.index 83=x.index 83 ∧
      (∀ i, i<100 → (i<60 ∨ 69<i) → i≠88 → i≠89 → i≠90 → y.index i=x.index i) := by
  obtain ⟨y,run,head,next,frame,v,f,z,hi,lo,er,ans,hold⟩ := writeNode (sc:=sc) (u:=u) lo zero hl.room hr.room
  refine ⟨y,run,?_,next,frame,v,f,z,hi,lo,er,ans,hold⟩
  rw [head,label,hl.value tag,hr.value tag,tag]
  by_cases aa : same (blockOf item) l = true <;> by_cases bb : same (blockOf item) r = true <;>
    simp_all [word,join,childWord_exact]

#print axioms cached
#print axioms writeNode
#print axioms childRun
end PortIndexNode
