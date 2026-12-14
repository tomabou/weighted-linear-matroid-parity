import PortSeedPair

/-! The two adjacent leaves have exactly the same parent. Move the
descriptor cursor by four only after the second record. -/
namespace PortSeedPair
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart
open PortChart.Replay (many manyRun)
set_option maxHeartbeats 700000

variable {F P : Type} {u : Input F P} {x y z : Ctrl F P}
  {p q a b c j k : Nat} {r s : Bool}

structure Both (x : Ctrl F P) (q leaf parent sender first second : Nat)
    (row : Bool) : Prop where
  yes : Stored x q leaf parent sender first true row
  no : Stored x (q+6) (leaf+1) parent sender second false row

theorem Both.copy (h : Both x q a b c p k s)
    (e : ∀ i,q≤i → i<q+12 → y.index i=x.index i) :
    Both y q a b c p k s :=
  ⟨h.yes.copy (fun i l u=>e _ (by omega) (by omega)),
    h.no.copy (fun i l u=>e _ (by omega) (by omega))⟩

def step := many 71 4 ;;ₚ block [.inc 75]
def pair (row : Bool) := one true row ;;ₚ one false row ;;ₚ step

structure Double (x y : Ctrl F P) (row : Bool) : Prop
    extends Frame x y (x.index 70) (x.index 70+12) plain where
  data : Both y (x.index 70) (x.index 72) (x.index 71) (x.index 77)
    (x.index (root true row)) (x.index (root false row)) row
  pos : y.index 70=x.index 70+12
  leaf : y.index 72=x.index 72+2
  parent : y.index 71=x.index 71+4
  current : y.index 75=x.index 75+1
  stop : y.index 76=x.index 76
  ptr : y.index 77=x.index 77
  name : y.index 78=x.index 78

theorem rootBounds (d r : Bool) : 80≤root d r ∧ root d r<84 := by
  cases d <;> cases r <;> decide

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

theorem pairRun (sc : Scalars P) (u : Input F P) (row : Bool)
    (h : 100≤x.index 70) :
    ∃ y, Runs sc u (pair row) x y 51 ∧ Double x y row := by
  obtain ⟨a,g,e⟩ := oneRun sc u true row h
  have c := e.pos
  obtain ⟨b,k,f⟩ := oneRun sc u false row (x:=a) (by omega)
  have keep (i) (l : writer i) (m : i<100) := e.keep i l (by omega)
  have low (i) (l : writer i) (m : i<100) : b.index i=x.index i :=
    (f.keep _ l (by omega)).trans (keep i l m)
  have first := e.record.copy (y:=b) (by
    intro i l m
    exact f.keep i (by unfold writer plain;omega) (by omega))
  have sec := f.record
  have rt := rootBounds false row
  rw [c,e.leaf,keep 71 (by unfold writer plain;decide) (by decide),keep 77 (by unfold writer plain;decide) (by decide),
    keep (root false row) (by unfold writer plain;omega) (by omega)] at sec
  let w := setI b 71 (b.index 71+4)
  let y := setI w 75 (w.index 75+1)
  have late (i) (l : i≠71) (m : i≠75) : y.index i=b.index i := by
    unfold y w;rw [set_ne _ _ m,set_ne _ _ l]
  have out (i) (l : 75<i) (m : i<79) : y.index i=x.index i :=
    (late _ (by omega) (by omega)).trans (low i (by unfold writer;omega) (by omega))
  have pairAt : Both b (x.index 70) (x.index 72) (x.index 71) (x.index 77)
     (x.index (root true row)) (x.index (root false row)) row := ⟨first,sec⟩
  refine ⟨y,g.seq (k.seq ((manyRun sc u b 71 4).seq (straight sc u w [.inc 75]))),
    ⟨?_,f.val.trans e.val,f.field.trans e.field,f.res.trans e.res⟩,
    pairAt.copy (fun _ l _=>late _ (by omega) (by omega)),?_,?_,?_,?_,
    out _ (by decide) (by decide),out _ (by decide) (by decide),out _ (by decide) (by decide)⟩
  · intro i l o
    have iw : writer i := .inl l
    unfold plain at l
    exact (late _ (by omega) (by omega)).trans
      ((f.keep _ iw (by omega)).trans (e.keep _ iw (by omega)))
  · rw [late 70 (by decide) (by decide),f.pos,c]
  · rw [late 72 (by decide) (by decide),f.leaf,e.leaf]
  · exact congrArg (·+4) (low 71 (by unfold writer plain;decide) (by decide))
  exact congrArg Nat.succ (low 75 (by unfold writer plain;decide) (by decide))

#print axioms Both.copy
#print axioms rootBounds
#print axioms pairRun

end PortSeedPair
