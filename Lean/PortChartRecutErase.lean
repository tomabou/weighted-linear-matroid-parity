import PortChartRecutSlide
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

open PortChart.Replay (many manyRun)

def stage (k:Nat) := (block [.mov 14 36] ;;ₚ many 14 (2*k)) ;;ₚ
  block [.get 15 14,.mov 16 15,.lit 19 0,.lit 20 1]
def aim : List Atom := [.mov 17 16,.inc 17,.inc 17,.inc 17]
def publish : List Atom := [.inc 15,.inc 15,.inc 15,.save 14 15]
def eraseOne (k:Nat) := (((stage k ;;ₚ scan) ;;ₚ block aim) ;;ₚ slide) ;;ₚ block publish

theorem stageRun (sc:Scalars P) (u:Input F P) (x:Ctrl F P) (k:Nat)
    (h:x.index 36=T) (lo:48≤T) :
    ∃y,Runs sc u (stage k) x y (2*k+5) ∧ Untouched x y 14 20 ∧
      y.index 14=T+2*k ∧ y.index 15=x.index (T+2*k) ∧ y.index 16=x.index (T+2*k) ∧
      y.index 19=0 ∧ y.index 20=1 := by
  let v:=setI x 14 (x.index 36)
  let w:=setI v 14 (v.index 14+2*k)
  have a:Runs sc u (block [.mov 14 36]) x v 1:=straight sc u x _
  have b:Runs sc u (many 14 (2*k)) v w (2*k):=manyRun sc u _ _ _
  have ptr:w.index 14=T+2*k:=by change x.index 36+2*k=_;rw [h]
  have m:w.index (w.index 14)=x.index (T+2*k):=by
    rw [ptr];unfold w v;repeat rw [set_ne _ _ (by omega)]
  refine ⟨_,((a.seq b).seq (straight sc u w
    [.get 15 14,.mov 16 15,.lit 19 0,.lit 20 1])).mono (by simp <;> omega),
    ⟨?_,rfl,rfl,rfl⟩,ptr,m,m,rfl,rfl⟩
  intro i g;simp only [w,v,after,act];repeat rw [set_ne _ _ (by omega)]

structure Moved (x y:Ctrl F P) (T S l:Nat) : Prop where
  keep:∀i,i<14∨20<i→i≠T→i<S+3∨S+l+3≤i→y.index i=x.index i
  val:y.value=x.value
  field:y.field=x.field
  res:y.result=x.result
  head:y.index T=S+3
  copy:∀i,S≤i→i<S+l→y.index (i+3)=x.index i

theorem publishRun (sc:Scalars P) (u:Input F P) (old:Posted x y S l)
    (orig:x.index 14=T) (ptr:x.index 15=S)
    (lo:48≤T) (hi:T<S) :
    ∃z,Runs sc u (block publish) y z 4 ∧ Moved x z T S l := by
  have a: y.index 14=T:=(old.keep _ (by decide) (by omega)).trans orig
  have b: y.index 15=S:=(old.keep _ (by decide) (by omega)).trans ptr
  have e:after sc y publish=setI (setI (setI (setI y 15 (S+1)) 15 (S+2)) 15 (S+3))
      T (S+3):=by simp [publish,after,act,setI,put,a,b]
  have run:Runs sc u (block publish) y (after sc y publish) 4:=straight sc u y _
  rw [e] at run
  refine ⟨_,run,?_,old.val,old.field,old.res,set_eq _ _ _,?_⟩
  · intro i h ne g
    repeat rw [set_ne _ _ (by omega)]
    exact old.keep _ (by omega) g
  intro i l h
  repeat rw [set_ne _ _ (by omega)]
  exact old.copy i l h

theorem eraseRun (sc:Scalars P)
    (k:Nat) (xs:List Nat)
    (basePtr:x.index 36=T) (lo:48≤T) (pointer:x.index (T+2*k)=S) (room:T+2*k<S)
    (data:Block x.index S (stream t u R xs++i::ys))
    (first:x.index 12=j) (last:x.index 13=j+1)
    (pre:∀z∈xs,z≠j ∧ z≠j+1) (hit:i=j ∨ i=j+1) :
    ∃y,Runs sc u (eraseOne k) x y (2*k+28*xs.length+24) ∧
      Moved x y (T+2*k) S (3*xs.length) := by
  obtain ⟨a,r₁,h,p₁,p₂,p₃,z,o⟩:=stageRun sc u x k basePtr lo
  rw [pointer] at p₂ p₃
  have block₀:=data.copy (b:=a.index) (fun _ l _=>h.same _ (by omega))
  obtain ⟨v,r₂,q,e⟩:=scanRun sc u xs block₀ (by omega) p₃
    ((h.same _ (by decide)).trans first) ((h.same _ (by decide)).trans last) o z pre hit
  let w:=after sc v aim
  have r₃:Runs sc u (block aim) v w 4:=straight sc u _ _
  have cur:w.index 15=S:=(q.same 15 (by decide)).trans p₂
  have slot:w.index 14=T+2*k:=(q.same 14 (by decide)).trans p₁
  have dest:w.index 17=S+3*xs.length+3:=by change v.index 16+3=_;rw [e]
  obtain ⟨y,r₄,f⟩:=slideRun sc u (3*xs.length) (by omega) cur (show w.index 16=_ from e) dest
  obtain ⟨b,r₅,g⟩:=publishRun sc u f slot cur (by omega) room
  have keep (i) (bound:i<14 ∨ 20<i):w.index i=x.index i:=by
    simp only [w,aim,after,act]
    repeat rw [set_ne _ _ (by omega)]
    exact (q.same _ (by omega)).trans (h.same _ bound)
  refine ⟨b,((((r₁.seq r₂).seq r₃).seq r₄).seq r₅).mono (by omega),
    fun i hi ne out=>(g.keep i hi ne out).trans (keep i hi),g.val.trans (q.val.trans h.val),
    g.field.trans (q.field.trans h.field),g.res.trans (q.res.trans h.res),g.head,
    fun i l f=>(g.copy i l f).trans (keep _ (by omega))⟩

#print axioms stageRun
#print axioms publishRun
#print axioms eraseRun
end PortStrips.Recede
