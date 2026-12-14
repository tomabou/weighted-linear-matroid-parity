import PortChartTrack

/-! Compute the normalizing scalar in place, orientation and the three-way price tag. Inversion is reached only when the latest nonzero row has nonzero left entry. -/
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


variable {D : Job F P}

theorem Job.gateBound (D : Job F P) (j : Nat) : gate D.u j < D.u.m := by
  unfold gate
  cases h : sender D.u j with
  | some i => exact (sender_some h).row
  | none => exact D.legal.1

theorem Track.entries (h : Track D x j D.u.m D.u.m y) (raw : Raw D x)
    (hj : j < count D.u) :
    y.field (y.index 77)=X D.u j (gate D.u j) ∧ y.field (y.index 78)=Y D.u j (gate D.u j) := by
  rw [h.left,h.right,h.save.field]
  have hu : seenRow D j D.u.m=gate D.u j := rfl
  rw [hu]
  exact ⟨raw _ (D.gateBound j) _ (by omega),raw _ (D.gateBound j) _ (by omega)⟩

def label (d l r : Nat) := block [.lit 79 d,.mov 80 l,.mov 81 r]
def scoreX := inverse 54 77 ;;ₚ block [.prod 54 78 54] ;;ₚ label 1 52 53
def scoreY := fork (.zero (.ptr 78)) (label 0 53 52) (label 2 53 52)
def score := fork (.zero (.ptr 77)) scoreY scoreX

structure Scored (D : Job F P) (x : Ctrl F P) (j : Nat) (z : Ctrl F P) : Prop where
  ix : ∀ i, i<73 ∨ 100≤i → z.index i=x.index i
  val : z.value=x.value
  res : z.result=x.result
  field : z.field=put x.field (D.coef+j) (PortPivot.amount D.u j)
  gate : z.index 76=PortPivot.gate D.u j
  kind : z.index 79=D.kind j
  lead : z.index 80=PortPivot.lead D.u j
  trail : z.index 81=PortPivot.trail D.u j

theorem scoreRun (h : Track D x j D.u.m D.u.m y) (a : x.index 52 = 2*j)
    (b : x.index 53=2*j+1) (c : x.index 54=D.coef+j)
    (hj : j<count D.u) (raw : Raw D x) (zero : x.field (D.coef+j)=0) :
    ∃ z, Runs D.sc D.u score y z 7 ∧ Scored D x j z := by
  obtain ⟨p,q⟩ := h.entries raw hj
  have s := (h.save.ix 52 (by decide)).trans a
  have t := (h.save.ix 53 (by decide)).trans b
  have d := (h.save.ix 54 (by decide)).trans c
  have keep (k l r : Nat) (z : Ctrl F P) (e : z.index=y.index) :
      ∀ i, i<73 ∨ 100≤i →
      (after D.sc z [.lit 79 k,.mov 80 l,.mov 81 r]).index i=x.index i := by
    intro i hi
    simp only [after,act,key,ite_eq_right (show i≠79 by omega),ite_eq_right (show i≠80 by omega),
      ite_eq_right (show i≠81 by omega),e,h.save.ix _ hi]
  by_cases m : y.field (y.index 77)=0
  · have n : X D.u j (gate D.u j)=0 := p.symm.trans m
    have left : y.index 53 = lead D.u j := by rw [lead,ite_eq_left n];exact t
    have right : y.index 52 = trail D.u j := by rw [trail,ite_eq_left n];exact s
    have data : y.field=put x.field (D.coef+j) (PortPivot.amount D.u j) := by
      rw [h.save.field,PortPivot.amount,ite_eq_right (fun e=>e.2 n)]
      funext i
      unfold put
      split
      · subst i;exact zero
      · rfl
    by_cases f : y.field (y.index 78)=0
    · have empty : ¬ Live D.u j (gate D.u j) := by
        intro k
        exact k.elim (fun e=>e n) (fun e=>e (q.symm.trans f))
      have kind : 0=D.kind j := by rw [Job.kind,ite_eq_right empty]
      refine ⟨_,(Runs.yes (d:=.zero (.ptr 77)) m
        (Runs.yes (d:=.zero (.ptr 78)) f (straight D.sc D.u y [.lit 79 0,.mov 80 53,.mov 81 52])
          (label 2 53 52)) scoreX).mono (by decide),
        keep 0 53 52 y rfl,h.save.val,h.save.res,data,h.last,kind,left,right⟩
    · have some : Live D.u j (gate D.u j) := .inr (fun e=>f (q.trans e))
      have kind : 2=D.kind j := by rw [Job.kind,ite_eq_left some,ite_eq_left n]
      exact ⟨_,(Runs.yes (d:=.zero (.ptr 77)) m
        (Runs.no (d:=.zero (.ptr 78)) f (straight D.sc D.u y [.lit 79 2,.mov 80 53,.mov 81 52])
          (label 0 53 52)) scoreX).mono (by decide),
        keep 2 53 52 y rfl,h.save.val,h.save.res,data,h.last,kind,left,right⟩
  · have n : X D.u j (gate D.u j)≠0 := fun e=>m (p.trans e)
    have some : Live D.u j (gate D.u j) := .inl n
    have kind : 1=D.kind j := by rw [Job.kind,ite_eq_left some,ite_eq_right n]
    have left : y.index 52 = lead D.u j := by rw [lead,ite_eq_right n];exact s
    have right : y.index 53 = trail D.u j := by rw [trail,ite_eq_right n];exact t
    let w := setF y (y.index 54) (y.field (y.index 77))⁻¹
    let z := after D.sc w [.prod 54 78 54]
    have inv : Runs D.sc D.u (inverse 54 77) y w 1 := invRun D.sc D.u 54 m
    have prod : Runs D.sc D.u (block [.prod 54 78 54]) w z 1 := straight _ _ _ _
    have data : z.field=put x.field (D.coef+j) (PortPivot.amount D.u j) := by
      have loc78 : y.index 78 < D.E := by
        rw [h.right];exact D.rawLimit (D.gateBound j) (by omega)
      have ne : y.index 78 ≠ y.index 54 := by rw [d];unfold Job.coef;omega
      have src : w.field (w.index 78)=Y D.u j (gate D.u j) := (ite_eq_right ne).trans q
      have recp : w.field (w.index 54)=(X D.u j (gate D.u j))⁻¹ := by
        change put y.field (y.index 54) (y.field (y.index 77))⁻¹ (y.index 54)=_
        rw [put,ite_eq_left rfl,p]
      change put w.field (y.index 54) (w.field (w.index 78)*w.field (w.index 54))=_
      rw [src,recp,PortPivot.amount,ite_eq_left ⟨hj,n⟩,Field.div_eq_mul_inv]
      change put (put y.field (y.index 54) _) _ _=_
      rw [d,h.save.field]
      funext i
      unfold put
      split <;> rfl
    exact ⟨_,Runs.no (d:=.zero (.ptr 77)) m (inv.seq (prod.seq
      (straight D.sc D.u z [.lit 79 1,.mov 80 52,.mov 81 53]))) scoreY,
      keep 1 52 53 z rfl,h.save.val,h.save.res,data,h.last,kind,left,right⟩

end PortChart
