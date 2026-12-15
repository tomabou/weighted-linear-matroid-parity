import PortChartRow

/-! A complete in-place dense pivot routine with bounded steps, guarded inversion, one row of delayed erasures, and frame conditions for all three independent memory banks. -/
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
def pivotSeed := inverse 65 64 ;;ₚ block [.lit 68 0,.mov 69 38,.mov 70 63]
def lastRow := block [.mov 71 62,.lit 72 0]
def eraseCell := block [.sub 71 6 6,.inc 71,.inc 72]
def sweep := pivotSeed ;;ₚ loop (.le 37 68) pivotRow ;;ₚ lastRow ;;ₚ loop (.le 37 72) eraseCell

structure Start (D : Page F) (x : Ctrl F P) : Prop where
  lay : Layout D x
  zero : x.field D.scratch=0
  nz : D.M D.row D.col ≠ 0
  data : ∀ i<D.n, ∀ j<D.n, x.field (D.addr i j) = D.M i j

structure Wipe (D : Page F) (b₀ x : Ctrl F P) (b : Nat) : Prop where
  keep : Fixed D b₀ x
  ptr : x.index 71=D.addr D.row b
  col : x.index 72=b
  data : ∀ i<D.n, ∀ j<D.n, x.field (D.addr i j) =
    if i=D.row ∧ b≤j then D.M i j else D.next i j

structure Finish (D : Page F) (b₀ x : Ctrl F P) : Prop where
  keep : Fixed D b₀ x
  data : ∀ i<D.n, ∀ j<D.n, x.field (D.addr i j) = D.next i j

theorem seed (sc : Scalars P) (u : Input F P) (h : Start D x) :
    ∃ y, Runs sc u pivotSeed x y 4 ∧ Progress D x y 0 0 := by
  have p := h.lay
  have ez : x.field (x.index 64) = D.M D.row D.col := by rw [p.pivot,h.data _ D.hr _ D.hc]
  have n : x.field (x.index 64) ≠ 0 := by rw [ez];exact h.nz
  have run := invRun sc u 65 n
  rw [p.inv,ez] at run
  let y := setF x (D.scratch+4) (D.M D.row D.col)⁻¹
  let a : List Atom := [.lit 68 0,.mov 69 38,.mov 70 63]
  let z := after sc y a
  have w : Writes x y (D.scratch+4) (D.scratch+6) (D.M D.row D.col)⁻¹ := Writes.single _ _ _ _
  have g := D.gap
  refine ⟨z,run.seq (straight sc u y a),⟨?_,rfl,rfl,?_,?_,?_⟩,rfl,?_,?_,?_⟩
  · intro i hi
    simp only [z,a,after,act,setI,put,ite_eq_right (show i≠68 by omega),ite_eq_right (show i≠69 by omega),
      ite_eq_right (show i≠70 by omega),y,setF]
  · intro r hr
    unfold Outside at hr
    exact w.away (by omega) (by omega)
  · exact (w.away (by omega) (by omega)).trans h.zero
  · exact w.get (by omega)
  · change x.index 38 = D.addr 0 0
    simp [Page.addr,p.base]
  · exact p.colHead
  · intro i hi j hj
    have := D.low i j
    rw [Page.updated,ite_eq_right (by omega)]
    exact (w.away (by omega) (by omega)).trans (h.data i hi j hj)

theorem reenter (sc : Scalars P) (u : Input F P) (lay : Layout D b₀)
    (h : Progress D b₀ x D.n 0) : ∃ z, Runs sc u lastRow x z 2 ∧ Wipe D b₀ z 0 := by
  have g := lay.keep h.keep.ix
  refine ⟨_,straight sc u x [.mov 71 62,.lit 72 0],h.keep.edit ?_ rfl rfl rfl,g.rowHead,rfl,?_⟩
  · intro i hi
    simp only [after,act,setI,put,ite_eq_right (show i≠71 by omega),ite_eq_right (show i≠72 by omega)]
  · intro i hi j hj
    change x.field _ = _
    rw [h.matrix _ hi _ hj,Page.updated]
    split <;> split <;> first | rfl | omega

theorem wipeStep (sc : Scalars P) (u : Input F P) (lay : Layout D b₀)
    (h : Wipe D b₀ x b) (hb : b < D.n) :
    ∃ z, Runs sc u eraseCell x z 3 ∧ Wipe D b₀ z (b+1) := by
  have g := lay.keep h.keep.ix
  have lo := D.low D.row b
  have up := D.high D.hr hb
  have sep := D.gap
  have e := straight sc u x [.sub 71 6 6,.inc 71,.inc 72]
  have z0 : x.field (x.index 6)-x.field (x.index 6) = 0 := by grind
  let y := setF x (D.addr D.row b) 0
  let z := after sc y [.inc 71,.inc 72]
  have w : Writes x y (D.addr D.row b) (D.scratch+6) 0 := Writes.single _ _ _ _
  have g' := h.keep.write w (.inr ⟨lo,up⟩)
  have pat : after sc x [.sub 71 6 6,.inc 71,.inc 72] = z := by
    change after sc (setF x (x.index 71) (x.field (x.index 6)-x.field (x.index 6))) [.inc 71,.inc 72] = _
    rw [h.ptr,z0]
  rw [pat] at e
  refine ⟨_,e,g'.edit ?_ rfl rfl rfl,?_,congrArg (·+1) h.col,?_⟩
  · intro i hi
    simp only [z,after,act,setI,put,ite_eq_right (show i≠71 by omega),ite_eq_right (show i≠72 by omega)]
  · change x.index 71 + 1 = _
    rw [h.ptr];unfold Page.addr;omega
  · intro i hi j hj
    have := D.low i j
    change y.field _ = _
    rw [w.data _ (by omega)]
    split
    · rename_i eq
      obtain ⟨rfl,rfl⟩ := D.injective hj hb eq
      rw [ite_eq_right (by omega),Page.next,sweepEntry,ite_eq_left (.inl rfl)]
    · rename_i ne
      have n : ¬ (i=D.row ∧ j=b) := by rintro ⟨rfl,rfl⟩;exact ne rfl
      rw [h.data _ hi _ hj]
      split <;> split <;> first | rfl | omega

def sweepTime (n : Nat) := n*(17*n+11)+5*n+8

theorem sweepRun (sc : Scalars P) (u : Input F P) (h : Start D x) :
    ∃ y, Runs sc u sweep x y (sweepTime D.n) ∧ Finish D x y := by
  obtain ⟨a,p,ha⟩ := seed sc u h
  have row (i : Nat) (hi : i < D.n) (y : Ctrl F P) (w : Progress D x y i 0) :
      ¬ test y (.le 37 68) ∧ ∃ z, Runs sc u pivotRow y z (17*D.n+9) ∧ Progress D x z (i+1) 0 :=
    ⟨by rw [test,(h.lay.keep w.keep.ix).dim,w.row];omega,w.rowRun sc u h.lay hi⟩
  have done (y : Ctrl F P) (w : Progress D x y D.n 0) : test y (.le 37 68) := by
    rw [test,(h.lay.keep w.keep.ix).dim,w.row];omega
  obtain ⟨b,q,hb⟩ := iterate (fun i y => Progress D x y i 0) ha row done
  obtain ⟨c,r,hc⟩ := reenter sc u h.lay hb
  have col (i : Nat) (hi : i < D.n) (y : Ctrl F P) (w : Wipe D x y i) :
      ¬ test y (.le 37 72) ∧ ∃ z, Runs sc u eraseCell y z 3 ∧ Wipe D x z (i+1) :=
    ⟨by rw [test,(h.lay.keep w.keep.ix).dim,w.col];omega,wipeStep sc u h.lay w hi⟩
  have endCol (y : Ctrl F P) (w : Wipe D x y D.n) : test y (.le 37 72) := by
    rw [test,(h.lay.keep w.keep.ix).dim,w.col];omega
  obtain ⟨z,f,hz⟩ := iterate (fun i y => Wipe D x y i) hc col endCol
  refine ⟨_,(p.seq (q.seq (r.seq f))).mono (by unfold sweepTime;rw [show 17*D.n+9+2=17*D.n+11 by omega];omega),hz.keep,?_⟩
  intro i hi j hj
  rw [hz.data _ hi _ hj,ite_eq_right (by omega)]

end PortChart

