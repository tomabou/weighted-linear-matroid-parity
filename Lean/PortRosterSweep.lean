import PortRosterLanes
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Uniform RAM scan over the persistent slot bank and the two temporary
lanes. The loop invariant states the *exact* three words in every lane,
including those whose contents have not been inspected yet. -/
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

def body (m : Mode) := fetch ;;ₚ compute m ;;ₚ save ;;ₚ nextWord

def sweep (t : Table) (m : Mode) :=
  prep t ;;ₚ loop (.le (header t) 15) (body m)

def fee (N : Nat) := 128*N+64

structure Stage (t : Table) (u : Input F P) (m : Mode) (x y : Ctrl F P) (i : Nat) : Prop where
  frame : Frame t u x y
  atSlot : Finger t u y i
  cells : ∀ j, j<64*u.n → getWord t u y j =
    if j<i then changeWord m (getWord t u x j) else getWord t u x j

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P}

theorem bodyRun (sc : Scalars P) {m : Mode} (h : Stage t u m x y i) (hi : i<64*u.n) :
    ∃ z, Runs sc u (body m) y z 20 ∧ Stage t u m x z (i+1) := by
  obtain ⟨a,p,f,r⟩ := fetchRun sc h.atSlot
  have pa := h.atSlot.quiet f
  obtain ⟨b,q,g,s⟩ := calcRun sc u m pa.toKeys
  obtain ⟨c,l,w⟩ := saveRun sc (pa.quiet g) hi
  obtain ⟨d,v,k,next⟩ := nextRun sc (w.keep (pa.quiet g))
  have frame : Frame t u y d := by
    refine ⟨?_,k.field.trans (w.field.trans (g.field.trans f.field)),
      k.val.trans (w.val.trans (g.val.trans f.val)),k.res.trans (w.res.trans (g.res.trans f.res))⟩
    intro j hj hb he
    rw [k.same _ (by omega),w.same _ (apartElse hi hb he),g.same _ (by omega),f.same _ (by omega)]
  refine ⟨d,p.seq (q.seq (l.seq v)),h.frame.trans frame,next,?_⟩
  intro j hj
  rw [getWord.same (x:=c) (y:=d) (fun _ a=>k.same _ (by omega))]
  by_cases eq : j=i
  · subst j
    rw [if_pos (by omega),w.target,s,r,h.cells i hi,if_neg (by omega)]
  have old : getWord t u b j=getWord t u y j :=
    getWord.same (fun _ a=>(g.same _ (by omega)).trans (f.same _ (by omega))) t u j
  rw [w.elsewhere hi hj eq,old,h.cells j hj]
  by_cases a : j<i
  · rw [if_pos a,if_pos (by omega)]
  rw [if_neg a,if_neg (by omega)]

theorem sweepRun (sc : Scalars P) (h : Layout t u x) (m : Mode) :
    ∃ y, Runs sc u (sweep t m) x y (fee (64*u.n)) ∧ Frame t u x y ∧
      ∀ j, j<64*u.n → getWord t u y j=changeWord m (getWord t u x j) := by
  obtain ⟨v,p,g,k⟩ := prepRun sc h
  have start : Stage t u m x v 0 := by
    refine ⟨Frame.scratch g t u,k,?_⟩
    intro j _
    rw [if_neg (by omega)]
    exact getWord.same (fun _ a=>g.same _ (by omega)) t u j
  let I := fun i y=>Stage t u m x y i
  have step (i : Nat) (hi : i<64*u.n) (y : Ctrl F P) (a : I i y) :
      ¬test y (.le (header t) 15) ∧ ∃ z, Runs sc u (body m) y z 20 ∧ I (i+1) z := by
    exact ⟨by rw [test,a.atSlot.dim,a.atSlot.cursor];omega,bodyRun sc a hi⟩
  have stop (y : Ctrl F P) (a : I (64*u.n) y) : test y (.le (header t) 15) := by
    rw [test,a.atSlot.dim,a.atSlot.cursor];omega
  obtain ⟨y,q,d⟩ := iterate I start step stop
  refine ⟨y,(p.seq q).mono (by unfold fee;omega),d.frame,?_⟩
  intro j hj
  rw [d.cells j hj,if_pos hj]

variable {r : Roster} {picked : Bool}

theorem projectRun (sc : Scalars P) (h : Layout t u x) (e : Encoded t u r x)
    (s : Shows (64*u.n) r picked R C) :
    ∃ y, Runs sc u (sweep t (.project picked)) x y (fee (64*u.n)) ∧
      Frame t u x y ∧ Encoded t u r y ∧ PortBitmap.Marked (64*u.n) (queueBase t u) R C (tape y) := by
  obtain ⟨y,p,f,g⟩ := sweepRun sc h (.project picked)
  refine ⟨y,p,f,?_,?_,?_⟩
  · intro i hi
    exact (congrArg Word.slot (g i hi)).trans (e i hi)
  · intro i hi
    have w := congrArg Word.left (g i hi)
    change y.index (queueBase t u+i)=(Slot.rows picked (Slot.ofCode (x.index (extent t u+i)))).toNat at w
    change y.index (queueBase t u+i)≠0 ↔ i∈R
    rw [w,e i hi,Slot.decode,←s.rows i hi]
    cases Slot.rows picked (r i) <;> decide
  intro i hi
  have w := congrArg Word.right (g i hi)
  change y.index (queueBase t u+64*u.n+i)=(Slot.cols picked (Slot.ofCode (x.index (extent t u+i)))).toNat at w
  change y.index (queueBase t u+64*u.n+i)≠0 ↔ i∈C
  rw [w,e i hi,Slot.decode,←s.cols i hi]
  cases Slot.cols picked (r i) <;> decide

theorem seedRunAll (sc : Scalars P) (h : Layout t u x)
    (v : PortBitmap.Marked (64*u.n) (queueBase t u) R C (tape x)) :
    ∃ y, Runs sc u (sweep t .seed) x y (fee (64*u.n)) ∧ Frame t u x y ∧
      Encoded t u (initial R C) y ∧ PortBitmap.Marked (64*u.n) (queueBase t u) R C (tape y) := by
  obtain ⟨y,p,f,g⟩ := sweepRun sc h .seed
  refine ⟨y,p,f,?_,?_,?_⟩
  · intro i hi
    have a := v.rows i hi
    have b := v.cols i hi
    change x.index (queueBase t u+i)≠0 ↔ i∈R at a
    change x.index (queueBase t u+64*u.n+i)≠0 ↔ i∈C at b
    have l : x.index (queueBase t u+i)=0 ↔ i∉R := by simp [←a]
    have k : x.index (queueBase t u+64*u.n+i)=0 ↔ i∉C := by simp [←b]
    have w := congrArg Word.slot (g i hi)
    change y.index (extent t u+i)=(seed (x.index (queueBase t u+i)) (x.index (queueBase t u+64*u.n+i))).code at w
    rw [w,seed]
    by_cases rr : i∈R <;> by_cases cc : i∈C <;> simp [initial,l,k,rr,cc]
  · intro i hi
    have w : y.index (queueBase t u+i)=x.index (queueBase t u+i) := congrArg Word.left (g i hi)
    change y.index (queueBase t u+i)≠0 ↔ i∈R
    rw [w];exact v.rows i hi
  intro i hi
  have w : y.index (queueBase t u+64*u.n+i)=x.index (queueBase t u+64*u.n+i) := congrArg Word.right (g i hi)
  change y.index (queueBase t u+64*u.n+i)≠0 ↔ i∈C
  rw [w];exact v.cols i hi

theorem clearRun (sc : Scalars P) (h : Layout t u x) (e : Encoded t u r x) :
    ∃ y, Runs sc u (sweep t .clear) x y (fee (64*u.n)) ∧ Frame t u x y ∧
      Encoded t u (fun i=>(r i).clear) y := by
  obtain ⟨y,p,f,g⟩ := sweepRun sc h .clear
  refine ⟨y,p,f,?_⟩
  intro i hi
  have w := congrArg Word.slot (g i hi)
  change y.index (extent t u+i)=(Slot.ofCode (x.index (extent t u+i))).clear.code at w
  rw [w,e i hi,Slot.decode]

#print axioms sweepRun
#print axioms seedRunAll
#print axioms projectRun
#print axioms clearRun
end PortRoster
