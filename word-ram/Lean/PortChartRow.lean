import PortChartPage

/-! Checked inner loop: an untouched pivot-row read and one destination write per cell. Pointer movement is charged, including the auxiliary column pass. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P} {i j k l r c a b : Nat}


variable {D : Page F} {b₀ : Ctrl F P}

def stepCell := putCell ;;ₚ block [.inc 69,.inc 70,.inc 71,.inc 72]
def beginRow := putFactor ;;ₚ block [.mov 71 62,.lit 72 0]
def pivotRow := beginRow ;;ₚ loop (.le 37 72) stepCell ;;ₚ block [.inc 68]

theorem Inner.run (sc : Scalars P) (u : Input F P) (h : Inner D b₀ x a b)
    (lay : Layout D b₀) (ha : a < D.n) (hb : b < D.n) :
    ∃ z, Runs sc u stepCell x z 15 ∧ Inner D b₀ z a (b+1) := by
  have g := D.gap
  have low := D.low a b
  have high := D.high ha hb
  have p := h.work
  have s := lay.keep p.keep.ix
  have z0 : readF x 6 = 0 := by rw [readF,s.zero,p.keep.zero]
  obtain ⟨y,run,w⟩ := cellRun sc u (x:=x) (by rw [p.main,s.aux];omega) z0
  rw [p.main,s.aux] at w
  have done := p.keep.write w (.inr ⟨low,high⟩)
  let ops : List Atom := [.inc 69,.inc 70,.inc 71,.inc 72]
  let z := after sc y ops
  have keep : Fixed D b₀ z := by
    refine done.edit ?_ rfl rfl rfl
    intro i hi
    simp only [z,ops,after,act,setI,put,ite_eq_right (show i≠69 by omega),ite_eq_right (show i≠70 by omega),
      ite_eq_right (show i≠71 by omega),ite_eq_right (show i≠72 by omega)]
  refine ⟨z,run.seq (straight sc u y ops),⟨keep,?_,?_,?_,h.change (y:=y) lay ha hb w⟩,?_,?_,?_⟩
  · exact (congrFun w.key 68).trans p.row
  · change y.index 69+1 = _
    rw [w.key,p.main]; unfold Page.addr;omega
  · change y.index 70+1 = _
    rw [w.key,p.column];omega
  · change y.index 71+1 = _
    rw [w.key,h.rowPtr];unfold Page.addr;omega
  · exact congrArg (·+1) ((congrFun w.key 72).trans h.col)
  · exact (w.away (by omega) (by omega)).trans h.factor

theorem Progress.openRow (sc : Scalars P) (u : Input F P) (h : Progress D b₀ x a 0)
    (lay : Layout D b₀) (ha : a<D.n) :
    ∃ z, Runs sc u beginRow x z 7 ∧ Inner D b₀ z a 0 := by
  have g := D.gap
  have s := lay.keep h.keep.ix
  have z0 : readF x 6 = 0 := by rw [readF,s.zero,h.keep.zero]
  obtain ⟨y,run,w⟩ := factorRun sc u (x:=x) (by rw [s.zero,s.aux];omega) z0
  rw [s.factor,s.aux] at w
  have done := h.keep.write w (.inl rfl)
  let ops : List Atom := [.mov 71 62,.lit 72 0]
  let z := after sc y ops
  have keep : Fixed D b₀ z := by
    refine done.edit ?_ rfl rfl rfl
    intro i hi
    simp only [z,ops,after,act,setI,put,ite_eq_right (show i≠71 by omega),ite_eq_right (show i≠72 by omega)]
  refine ⟨z,run.seq (straight sc u y ops),⟨keep,(congrFun w.key 68).trans h.row,
    (congrFun w.key 69).trans h.main,(congrFun w.key 70).trans h.column,?_⟩,
    (congrFun w.key 62).trans s.rowHead,rfl,?_⟩
  · intro i hi j hj
    have := D.low i j
    exact (w.away (by omega) (by omega)).trans (h.matrix i hi j hj)
  · have e := h.matrix a ha _ D.hc
    rw [Page.updated,ite_eq_right (by omega)] at e
    refine (w.get (by omega)).trans ?_
    simp only [factorValue,h.row,s.col,readF,s.inv,h.keep.inv,h.column,Nat.add_zero,e,factor]

omit [DecidableEq F] [DecidableLE P] in
theorem Inner.close (sc : Scalars P) (h : Inner D b₀ x a D.n) :
    Progress D b₀ (after sc x [.inc 68]) (a+1) 0 := by
  have p := h.work
  refine ⟨p.keep.edit ?_ rfl rfl rfl,congrArg (·+1) p.row,?_,?_,?_⟩
  · intro i hi
    simp only [after,act,setI,put,ite_eq_right (show i≠68 by omega)]
  · change x.index 69 = _
    rw [p.main]; unfold Page.addr; rw [Nat.succ_mul];omega
  · change x.index 70 = _
    rw [p.column]; unfold Page.addr; rw [Nat.succ_mul];omega
  · intro i hi j hj
    have f := p.matrix _ hi _ hj
    change x.field _ = _
    rw [f,Page.updated,Page.updated]
    split <;> split <;> first | rfl | omega

theorem Progress.rowRun (sc : Scalars P) (u : Input F P) (h : Progress D b₀ x a 0)
    (lay : Layout D b₀) (ha : a<D.n) :
    ∃ y, Runs sc u pivotRow x y (17*D.n+9) ∧ Progress D b₀ y (a+1) 0 := by
  obtain ⟨v,b,hv⟩ := h.openRow sc u lay ha
  have body (j : Nat) (hj : j<D.n) (y : Ctrl F P) (q : Inner D b₀ y a j) :
      ¬ test y (.le 37 72) ∧ ∃ z, Runs sc u stepCell y z 15 ∧ Inner D b₀ z a (j+1) :=
    ⟨by rw [test,(lay.keep q.work.keep.ix).dim,q.col];omega,q.run sc u lay ha hj⟩
  have stop (y : Ctrl F P) (q : Inner D b₀ y a D.n) : test y (.le 37 72) := by
    rw [test,(lay.keep q.work.keep.ix).dim,q.col];omega
  obtain ⟨w,r,hw⟩ := iterate (fun j y => Inner D b₀ y a j) hv body stop
  have c := straight sc u w [.inc 68]
  exact ⟨_,(b.seq (r.seq c)).mono (by change 7+(D.n*(15+2)+1+1) ≤ _;omega),hw.close sc⟩

end PortChart

