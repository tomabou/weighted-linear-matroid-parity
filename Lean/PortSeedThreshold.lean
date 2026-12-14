import PortSeedRaw
import PortIndexSafeFastCut

/-! Initialize a strict-positive scan directly from the untrimmed
lane header. Sender and forbidden block come from memory. The lower
bound is computed in the actual Lex value registers. -/
namespace PortSeedThreshold
open Lean.Grind PortChart ParityCode ParityMachine
open PortIndexSafeLoop (Entered)
open PortIndexFootprint (Safe)
open FiveScanIndex (Tree depth)
open PortIndexPacket (price)
open PortIndexThreshold (limit)
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] [OrderedAdd P] {sc : Scalars P} {u : Input F P} {x y : Ctrl F P}
  {foot : Nat → Prop} {f : Nat → Nat} {t : Tree Nat Nat} {k m : Nat}

def afterLoad : List Atom := [.mov 62 101,.inc 62,.inc 62,.get 62 62,.mov 100 62]
def beginPass : Cmd := block (PortLaneEnter.boot 101) ;;ₚ block afterLoad

def offset := beginPass ;;ₚ block PortIndexBounds.init ;;ₚ block PortIndexBounds.lower

def source (x : Ctrl F P) := x.index (x.index 101+2)
def root (x : Ctrl F P) := x.index (x.index 101+4)

structure Setup (x y : Ctrl F P) : Prop where
  read : y.index 62=source x
  parent : y.index 100=source x
  tag : y.index 64=x.index (source x)
  cursor : y.index 91=root x
  stack : y.index 93=x.index 87
  floor : y.index 87=x.index 87
  alloc : y.index 60=x.index 60
  zero : y.index 65=0
  one : y.index 84=1
  noAnswer : y.index 83=0
  noTail : y.index 86=0
  keep : ∀ i,i<50 ∨ 101≤i → y.index i=x.index i
  value : y.value=x.value
  field : y.field=x.field
  result : y.result=x.result

theorem Setup.readAfter (hi : 128≤x.index 101) (l : PortLaneEnter.Loaded x y 101)
    (k : ∀ i,i<50 → y.index i=x.index i) :
    Setup x (after sc y afterLoad) := by
  have high := l.keep 101 (by decide)
  have m : y.index 101+1+1=x.index 101+2 := by omega
  have read : (after sc y afterLoad).index 62=source x := by
    simp [afterLoad,after,act,setI,put,m,show x.index 101+2≠62 by omega]
    exact l.keep _ (by omega)
  refine ⟨read,read,l.tag,l.cursor,l.stack,l.floor,l.alloc,l.zero,l.one,
    l.noAnswer,l.noTail,?_,l.value,l.field,l.result⟩
  intro i h
  have same : y.index i=x.index i := h.elim (k _) (fun a=>l.keep _ (by omega))
  simp only [afterLoad,after,act,setI,put,show i≠62 by omega,
    show i≠100 by omega,ite_false,same]

theorem beginHere (hi : 128≤x.index 101) (actual : 128≤source x) :
    ∃ y, Runs sc u beginPass x y 19 ∧ Setup x y := by
  have load := PortLaneEnter.loaded (x:=x) (sc:=sc) (lane:=101)
    (by decide) (by omega) (by unfold source at actual;omega)
  have s := Setup.readAfter (sc:=sc) hi load (fun i h=>PortLaneEnter.keepLow 101 i h)
  exact ⟨_,(straight sc u x (PortLaneEnter.boot 101)).seq (straight sc u _ afterLoad),s⟩

structure Shifted (x y : Ctrl F P) : Prop where
  parent : y.index 100=source x
  stack : y.index 93=x.index 87
  floor : y.index 87=x.index 87
  alloc : y.index 60=x.index 60
  bound : limit y= -price x (source x)
  keep : ∀ i,i<50 ∨ 101≤i → y.index i=x.index i
  value : ∀ i,i≠7 → i≠8 → i≠9 → y.value i=x.value i
  field : y.field=x.field
  result : y.result=x.result

theorem enter (hi : 128≤x.index 101) (actual : 128≤source x)
    (tag : x.index (source x)=k+1) (low : 128≤m) (fits : m≤x.index 87)
    (cur : Safe foot m f x.index t (root x)) (above : ∀ i,foot i → 128≤i) :
    ∃ y, Runs sc u offset x y 24 ∧ Shifted x y ∧ Entered foot m k f t [] y := by
  obtain ⟨a,ra,p⟩ := beginHere (sc:=sc) (u:=u) hi actual
  obtain ⟨y,r,b,s,v,h,o⟩ := PortIndexBounds.lowerRun (sc:=sc) (u:=u)
    (x:=a) (by rw [p.read];omega)
  have keep (i) (l : i<50 ∨ 101≤i) := (s i (by omega)).trans (p.keep i l)
  have st := (s 93 (by decide)).trans p.stack
  refine ⟨y,ra.seq r,
    ⟨(s 100 (by decide)).trans p.parent,st,(s 87 (by decide)).trans p.floor,
      (s 60 (by decide)).trans p.alloc,?_,keep,
      fun i e f g=>(v i e f g).trans (congrFun p.value i),h.trans p.field,o.trans p.result⟩,
    by omega,?_,.nil (by rw [st];exact fits),
    (s 64 (by decide)).trans (p.tag.trans tag),(s 65 (by decide)).trans p.zero,
    (s 84 (by decide)).trans p.one,(s 83 (by decide)).trans p.noAnswer,
    (s 86 (by decide)).trans p.noTail⟩
  · rw [b,PortIndexThreshold.key,p.read,p.value];rfl
  rw [s 91 (by decide),p.cursor]
  exact cur.transport (Nat.le_refl _) (fun i _ _ j => keep i (by have := above _ j;omega))
    (fun _ => id)

#print axioms Setup.readAfter
#print axioms beginHere
#print axioms enter

end PortSeedThreshold
