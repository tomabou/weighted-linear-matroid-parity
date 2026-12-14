import PortIndexBounds
import PortDeadlineMerge

/-! Exact equality detector, separate from the two strict positive slack
cuts. Its node reads the real lexicographic key in indexed memory. -/
namespace PortZero
open Lean.Grind ParityCode ParityMachine
open PortChart hiding key read
open PortChart.PriceBank (regs ptrs lex read)
open ParityPrice (Lex)
open FiveScanIndex (Tree items depth)
open PortIndexPhysical (Resident)
open PortDeadlineMerge (key)
open PortIndexThreshold (limit)
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
variable {F P : Type} {x y z : Ctrl F P} {i j k n m r : Nat}
  {t l q : Tree Nat Nat} {b : Nat→Nat}

structure Frame (x y : Ctrl F P) : Prop where
  keep : ∀ i, i<61 ∨ 63<i ∧ i<89 ∨ 94<i → y.index i=x.index i
  test : y.index 90=x.index 90
  val : y.value=x.value
  mem : y.field=x.field
  res : y.result=x.result

theorem Frame.trans (a : Frame x y) (d : Frame y z) : Frame x z :=
  ⟨fun _ h=>(d.keep _ h).trans (a.keep _ h),d.test.trans a.test,
    d.val.trans a.val,d.mem.trans a.mem,d.res.trans a.res⟩

theorem Frame.refl (x : Ctrl F P) : Frame x x := ⟨fun _ _=>rfl,rfl,rfl,rfl,rfl⟩

theorem Frame.stable (a : Frame x y) (h : Resident n b x.index t i) :
    Resident n b y.index t i := h.transport (fun j k _=>a.keep j (by omega))

def found := block [.mov 92 62,.lit 91 0]
def goLeft := block [.mov 91 61]
def goRight := block [.mov 91 63]
def judge := lex (ptrs 62 94) (regs 8)
  (lex (regs 8) (ptrs 62 94) found goRight) goLeft
def body := block PortIndexLoad.load ;;ₚ block PortIndexThreshold.addr ;;ₚ judge
def search := loop (.le 91 90) body

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] {sc : Scalars P} {u : Input F P}

def choice (a b : Lex P) (i l r : Nat) :=
  if a≤b then if b≤a then (0,i) else (r,0) else (l,0)

theorem classify (zero : x.index 92=0) :
    ∃ y, Runs sc u judge x y 14 ∧ Frame x y ∧
      (y.index 91,y.index 92)=choice (read x (ptrs 62 94)) (read x (regs 8))
        (x.index 62) (x.index 61) (x.index 63) := by
  by_cases lo : read x (ptrs 62 94)≤read x (regs 8)
  · by_cases hi : read x (regs 8)≤read x (ptrs 62 94)
    · refine ⟨_,PortChart.PriceBank.yes lo (PortChart.PriceBank.yes hi
        (straight sc u x [.mov 92 62,.lit 91 0])),⟨?_,rfl,rfl,rfl,rfl⟩,?_⟩
      · intro i h;exact (by
          simp only [after,act,setI,put]
          split <;> try omega
          split <;> omega)
      simp only [choice,lo,hi,↓reduceIte];rfl
    · have go := PortChart.PriceBank.yes (R:=goLeft) lo (PortChart.PriceBank.no
        (L:=found) hi (straight sc u x [.mov 91 63]))
      refine ⟨_,go.mono (by decide),⟨?_,rfl,rfl,rfl,rfl⟩,?_⟩
      · intro i h;simp only [after,act,setI,put];split <;> omega
      simp only [choice,lo,hi,↓reduceIte];exact Prod.ext rfl zero
  have go := PortChart.PriceBank.no (L:=lex (regs 8) (ptrs 62 94) found goRight)
    lo (straight sc u x [.mov 91 61])
  refine ⟨_,go.mono (by decide),⟨?_,rfl,rfl,rfl,rfl⟩,?_⟩
  · intro i h;simp only [after,act,setI,put];split <;> omega
  simp only [choice,lo,↓reduceIte];exact Prod.ext rfl zero

theorem one (ptr : 100≤x.index 91) (node : x.index (x.index 91+1)=i) (hi : 100≤i)
    (zero : x.index 92=0) :
    ∃ y, Runs sc u body x y 23 ∧ Frame x y ∧
      (y.index 91,y.index 92)=choice (key x i) (limit x) i
        (x.index (x.index 91)) (x.index (x.index 91+2)) := by
  let a := after sc x PortIndexLoad.load
  have p : PortIndexLoad.Record x a := PortIndexLoad.loaded ptr (by rwa [node])
  let w := after sc a PortIndexThreshold.addr
  have stable (j : Nat) (ne : j≠94) : w.index j=a.index j := by
    simp only [w,PortIndexThreshold.addr,after,act,setI,put,ne,↓reduceIte]
  have low : Frame x w :=
    ⟨fun j h=>(stable _ (by omega)).trans (p.keep _ (by omega) (by omega) (by omega)
        (by omega) (by omega)),(stable _ (by decide)).trans
      (p.keep _ (by decide) (by decide) (by decide) (by decide) (by decide)),
      p.values,p.field,p.res⟩
  have left := (stable 61 (by decide)).trans p.lc
  have right := (stable 63 (by decide)).trans p.rc
  have mid := (stable 62 (by decide)).trans (p.item.trans node)
  have fresh := (stable 92 (by decide)).trans
    ((p.keep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans zero)
  obtain ⟨y,c,f,e⟩ := classify (sc:=sc) (u:=u) fresh
  have addr : w.index 94=i+1 := by
    have ix := p.item.trans node
    simp [w,PortIndexThreshold.addr,after,act,setI,put,ix]
  have same : read w (ptrs 62 94)=key x i := by
    simp [PortChart.PriceBank.read,ptrs,Adr.atReg,mid,addr,low.val,key]
  have eq : read w (regs 8)=limit x := by
    simp [PortChart.PriceBank.read,regs,Adr.atReg,low.val,limit]
  refine ⟨_,(straight sc u x PortIndexLoad.load).seq
    ((straight sc u a PortIndexThreshold.addr).seq c),low.trans f,?_⟩
  rw [same,eq,mid,left,right] at e
  exact e

#print axioms classify
#print axioms one
end PortZero
