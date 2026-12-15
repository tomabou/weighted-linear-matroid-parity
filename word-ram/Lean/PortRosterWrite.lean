import PortRosterSweep
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Change one resident slot from a raw, runtime-supplied index in
register 13. The only compile-time parameter is a map on the five
possible classes. The class itself is read from the physical bank. -/
namespace PortRoster
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud PortPivot
open PortEvent hiding flags
open ParityPriceDigits (count)
open TensorBlocks (Table)
open StencilPort (header)
open StencilStartup (directory)
open StencilRelink (Buffer)
open PortChart.Replay (Untouched jumped hop hopRun)
set_option maxHeartbeats 480000
set_option maxRecDepth 5000

variable {F P : Type} {u : Input F P} {x y z : Ctrl F P} {t : Table}
variable {R C : List Nat} {N i j : Nat}

variable {r : Roster} {f : Slot → Slot}

def prepare := block [.mov 21 12] ;;ₚ hop 21 13 1 ;;ₚ block [.lit 11 0,.get 19 21]
def changeAt (f : Slot → Slot) :=
  prepare ;;ₚ choose (fun s=>out (f s)) ;;ₚ block [.save 21 19]

structure Quiet (x y : Ctrl F P) : Prop where
  same : ∀ k, k≠11 → k≠19 → k≠21 → y.index k=x.index k
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

structure LocalWrite (t : Table) (u : Input F P) (x y : Ctrl F P) (j : Nat) : Prop where
  same : ∀ k, k≠11 → k≠19 → k≠21 → k≠extent t u+j → y.index k=x.index k
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem LocalWrite.frame (w : LocalWrite t u x y j) (hj : j<64*u.n) : Frame t u x y := by
  refine ⟨?_,w.field,w.val,w.res⟩
  intro i hi _ he
  exact w.same _ (by omega) (by omega) (by omega) (by omega)

theorem Encoded.scratch (e : Encoded t u r x) (f : Untouched x y 10 21) : Encoded t u r y := by
  have := bounds t u
  intro i hi;exact (f.same _ (by omega)).trans (e i hi)

theorem Quiet.encoded (q : Quiet x y) (e : Encoded t u r x) : Encoded t u r y := by
  have := bounds t u
  intro i hi;exact (q.same _ (by omega) (by omega) (by omega)).trans (e i hi)

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P}

theorem prepareRun (sc : Scalars P) (e : Encoded t u r x) (keys : Keys x)
    (start : x.index 12=extent t u) (at13 : x.index 13=j) (hj : j<64*u.n) :
    ∃ y, Runs sc u prepare x y (4*j+5) ∧ Quiet x y ∧ Keys y ∧
      y.index 21=extent t u+j ∧ y.index 19=(r j).code := by
  have := bounds t u
  let a := setI x 21 (x.index 12)
  let b := jumped a 21 1 j
  let c := setI b 11 0
  let d := setI c 19 (c.index (c.index 21))
  have s : a.index 13=j := at13
  have g := hopRun sc u a 21 13 1 (by decide) (by decide) (by decide)
  rw [s] at g
  have p : Runs sc u (block [.mov 21 12]) x a 1 := straight sc u x _
  have q : Runs sc u (block [.lit 11 0,.get 19 21]) b d 2 := straight sc u b _
  have keep (k : Nat) (h : k≠11) (l : k≠21) : c.index k=x.index k := by
    unfold c b jumped a
    rw [set_ne _ _ h,set_ne _ _ h,set_ne _ _ l,set_ne _ _ l]
  have quiet : Quiet x d :=
    ⟨fun k h m l=>(set_ne c _ m).trans (keep _ h l),rfl,rfl,rfl⟩
  have ptr : c.index 21=extent t u+j := by
    change x.index 12+j*1=_
    rw [start,Nat.mul_one]
  refine ⟨d,(p.seq (g.seq q)).mono (by omega),quiet,
    ⟨rfl,(quiet.same 16 (by decide) (by decide) (by decide)).trans keys.one,
      (quiet.same 17 (by decide) (by decide) (by decide)).trans keys.two,
      (quiet.same 18 (by decide) (by decide) (by decide)).trans keys.three⟩,ptr,?_⟩
  change c.index (c.index 21)=_
  rw [ptr,keep _ (by omega) (by omega),e j hj]

theorem changeRun (sc : Scalars P) (f : Slot → Slot) (e : Encoded t u r x) (keys : Keys x)
    (start : x.index 12=extent t u) (at13 : x.index 13=j) (hj : j<64*u.n) :
    ∃ y, Runs sc u (changeAt f) x y (4*j+15) ∧ LocalWrite t u x y j ∧ Encoded t u (edit r j f) y := by
  have := bounds t u
  obtain ⟨a,p,q,k,ptr,read⟩ := prepareRun sc e keys start at13 hj
  let b := setI a 19 (f (r j)).code
  let c := setI b (extent t u+j) (f (r j)).code
  have act1 : Runs sc u (out (f (Slot.ofCode (a.index 19)))) a b 1 := by
    rw [read,Slot.decode]
    exact straight sc u a [.lit 19 (f (r j)).code]
  have act2 : Runs sc u (block [.save 21 19]) b c 1 := by
    have x21 : b.index 21=extent t u+j := ptr
    have x19 : b.index 19=(f (r j)).code := rfl
    have v := straight sc u b [.save 21 19]
    simp only [after,act,x21,x19] at v
    exact v
  have w : LocalWrite t u x c j := by
    refine ⟨?_,q.field,q.val,q.res⟩
    intro i hi a1 a2 h
    unfold c b
    rw [set_ne _ _ h,set_ne _ _ a1,q.same _ hi a1 a2]
  refine ⟨c,(p.seq ((chooseRun (f:=fun s=>out (f s)) k act1).seq act2)).mono (by omega),w,?_⟩
  intro i hi
  by_cases eq : i=j
  · subst i;rw [edit,if_pos rfl];exact set_eq _ _ _
  rw [edit,if_neg eq,w.same _ (by omega) (by omega) (by omega) (by omega),e i hi]

#print axioms prepareRun
#print axioms changeRun
end PortRoster
