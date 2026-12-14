import PortLaneInitTagged
import PortRecordLaunch

/-! A source gives adjacent direct/indirect lanes. Each lane starts
with a raw (untrimmed) root and a null published head. Nothing about
having performed a threshold query is assumed at this stage. -/
namespace PortSeedPair
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart
open PortChart.Replay (many manyRun)
set_option maxHeartbeats 900000

variable {F P : Type} {u : Input F P} {x y z : Ctrl F P}
  {p q a b c j : Nat} {r s : Bool} {I J : Nat → Prop}

def root (direct row : Bool) : Nat :=
  if direct then (if row then 81 else 80) else (if row then 83 else 82)

def plain (i : Nat) := i<50 ∨ 50<i ∧ i<59 ∨ 80≤i ∧ i<84 ∨ 96≤i
def writer (i : Nat) := plain i ∨ i=71 ∨ 75≤i ∧ i<79
def reader (i : Nat) := plain i ∨ 70≤i ∧ i≤72 ∨ i=75 ∨ i=76

structure Frame (x y : Ctrl F P) (p q : Nat) (I : Nat → Prop) : Prop where
  keep : ∀ i, I i → i<p ∨ q≤i → y.index i=x.index i
  val : y.value=x.value
  field : y.field=x.field
  res : y.result=x.result

theorem Frame.join (e : Frame x y a b I) (f : Frame y z b c I)
    (l : a≤b) (h : b≤c) : Frame x z a c I :=
  ⟨fun i g m => (f.keep i g (by omega)).trans (e.keep i g (by omega)),
    f.val.trans e.val,f.field.trans e.field,f.res.trans e.res⟩

theorem Frame.reduce (e : Frame x y a b I) (sub : ∀ i, J i → I i) :
    Frame x y a b J :=
  ⟨fun i g => e.keep i (sub i g),e.val,e.field,e.res⟩

structure Stored (x : Ctrl F P) (q leaf parent sender tail : Nat)
    (direct row : Bool) : Prop where
  leafWord : x.index q=leaf
  descWord : x.index (q+1)=parent
  senderWord : x.index (q+2)=sender
  nullWord : x.index (q+3)=0
  tailWord : x.index (q+4)=tail
  modeWord : x.index (q+5)=PortLaneTag.word direct row

theorem Stored.copy (h : Stored x q a b c p r s)
    (e : ∀ i,q≤i → i<q+6 → y.index i=x.index i) :
    Stored y q a b c p r s :=
  ⟨(e _ (by omega) (by omega)).trans h.leafWord,
    (e _ (by omega) (by omega)).trans h.descWord,
    (e _ (by omega) (by omega)).trans h.senderWord,
    (e _ (by omega) (by omega)).trans h.nullWord,
    (e _ (by omega) (by omega)).trans h.tailWord,
    (e _ (by omega) (by omega)).trans h.modeWord⟩

def fetch (direct row : Bool) : List Atom := [.mov 50 77,.mov 86 (root direct row)]
def one (direct row : Bool) := block (fetch direct row) ;;ₚ
  block (PortLaneInitTagged.write direct row) ;;ₚ many 70 6 ;;ₚ block [.inc 72]

structure Single (x y : Ctrl F P) (direct row : Bool) : Prop
    extends Frame x y (x.index 70) (x.index 70+6) writer where
  record : Stored y (x.index 70) (x.index 72) (x.index 71) (x.index 77)
    (x.index (root direct row)) direct row
  pos : y.index 70=x.index 70+6
  leaf : y.index 72=x.index 72+1

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

theorem oneRun (sc : Scalars P) (u : Input F P) (direct row : Bool)
    (h : 100≤x.index 70) :
    ∃ y, Runs sc u (one direct row) x y 23 ∧ Single x y direct row := by
  let m := after sc x (fetch direct row)
  have q : m.index 70=x.index 70 := rfl
  have f : m.index 50=x.index 77 := rfl
  have g : m.index 86=x.index (root direct row) := by cases direct <;> cases row <;> rfl
  have a : m.index 71=x.index 71 := rfl
  have b : m.index 72=x.index 72 := rfl
  obtain ⟨v,run,t⟩ := PortLaneInitTagged.run (sc:=sc) (u:=u)
    (x:=m) direct row (by omega)
  let w := setI v 70 (v.index 70+6)
  let y := setI w 72 (w.index 72+1)
  have p : v.index 70=x.index 70 := (t.keep 70 (by omega) (by decide) (by decide) (by decide)).trans q
  have l : v.index 72=x.index 72 := (t.keep 72 (by omega) (by decide) (by decide) (by decide)).trans b
  have record : Stored v (x.index 70) (x.index 72) (x.index 71) (x.index 77)
      (x.index (root direct row)) direct row :=
    ⟨t.addr.trans b,t.chain.trans a,t.sender.trans f,t.receiver,t.tail.trans g,t.mode⟩
  refine ⟨y,(straight sc u x (fetch direct row)).seq
    (run.seq ((manyRun sc u v 70 6).seq (straight sc u w [.inc 72]))),
    ⟨?_,t.value,t.field,t.result⟩,record.copy ?_,congrArg (·+6) p,congrArg Nat.succ l⟩
  · intro i hi out
    unfold writer plain at hi
    unfold y w
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega),
      t.keep _ (by omega) (by omega) (by omega) (by omega)]
    simp [m,fetch,after,act,setI,put,show i≠50 by omega,show i≠86 by omega]
  intro i lo _
  unfold y w
  rw [set_ne _ _ (by omega),set_ne _ _ (by omega)]

#print axioms Frame.join
#print axioms Frame.reduce
#print axioms Stored.copy
#print axioms oneRun

end PortSeedPair
