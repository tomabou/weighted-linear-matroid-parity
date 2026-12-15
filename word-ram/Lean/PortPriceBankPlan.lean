import PortPriceBankClock

/-! Resolve all winning price addresses with genuine unary additions.
The address maneuver is proved once and run three times. -/
namespace PortChart.PriceBank
set_option linter.unusedSimpArgs false
open Lean.Grind PortChart PortController PortPivot PortEvent ParityCode ParityMachine
open ParityPrice (Lex)

def pairAddr (d e src b : Nat) : List Word :=
  [.copy d b,.add d src,.add d src,.copy e d,.inc e]
def address := block [.lit 76 16] ;;ₚ plan (pairAddr 66 67 30 76) ;;ₚ
    plan (pairAddr 68 69 31 44) ;;ₚ plan (pairAddr 70 71 32 44)
def launch := address ;;ₚ clockCmd

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {x : Ctrl F P} {sc : Scalars P} {u : Input F P}

structure AddrResult (x y : Ctrl F P) (d e v : Nat) : Prop where
  main : y.index d=v
  next : y.index e=v+1
  keep : ∀ i,i≠d → i≠e → i≠99 → y.index i=x.index i
  field : y.field=x.field
  value : y.value=x.value
  result : y.result=x.result

theorem addressPair (d e a b : Nat)
    (de : d≠e) (da : d≠a) (dl : d<98) (al : a<98) (el : e<98) :
    ∃ y, Runs sc u (plan (pairAddr d e a b)) x y (8*x.index a+7) ∧
      AddrResult x y d e (x.index b+2*x.index a) := by
  let q := pairAddr d e a b
  let y := done x q
  have valid : q.all Word.valid=true := by simp [q,pairAddr,Word.valid,da,dl,al]
  have st := unchanged x q
  refine ⟨y,(planRun sc u x q valid).mono ?_,?_,?_,?_,st.1,st.2.1,st.2.2⟩
  · simp only [q,pairAddr,bill,Word.fee,Word.write,added,key,
      ite_eq_right (show a≠d by omega),ite_eq_right (show a≠99 by omega),ite_eq_right (show d≠99 by omega),ite_true]
    omega
  · simp only [y,q,pairAddr,done,Word.write,added,key,
      ite_eq_right (show a≠d by omega),ite_eq_right (show a≠99 by omega),ite_eq_right (show d≠99 by omega),
      ite_eq_right (show d≠e by omega),ite_eq_right (show e≠99 by omega),ite_true]
    omega
  · simp only [y,q,pairAddr,done,Word.write,added,key,
      ite_eq_right (show a≠d by omega),ite_eq_right (show a≠99 by omega),ite_eq_right (show d≠99 by omega),
      ite_eq_right (show d≠e by omega),ite_eq_right (show e≠99 by omega),ite_true]
    omega
  · intro i id ie i99
    simp only [y,q,pairAddr,done,Word.write,added,key,ite_eq_right id,ite_eq_right ie,ite_eq_right i99]

variable (D : Job F P)
structure Seeded (x y : Ctrl F P) : Prop where
  pos : read y (regs 0)=clock D.sc D.u D.x D.d
  zero : y.value 4=0
  frame : ∀ i<66, y.index i=x.index i
  upper : ∀ i, 77≤i → i≠99 → y.index i=x.index i
  mem : y.field=x.field
  res : y.result=x.result
  value : ∀ i, 16≤i → y.value i=x.value i

theorem clockBootRun (h : PriceInput D x) :
    ∃ y, Runs D.sc D.u launch x y (24*D.u.n+32) ∧ Seeded D x y := by
  let seed := after D.sc x [.lit 76 16]
  have ini (i : Nat) (ne : i≠76) : seed.index i=x.index i := by
    simp [seed,after,act,setI,put,ne]
  obtain ⟨a,r,p⟩ := addressPair (sc:=D.sc) (u:=D.u) (x:=seed) 66 67 30 76
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨b,s,q⟩ := addressPair (sc:=D.sc) (u:=D.u) (x:=a) 68 69 31 44
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨c,t,w⟩ := addressPair (sc:=D.sc) (u:=D.u) (x:=b) 70 71 32 44
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have j : seed.index 30=D.d.line := (ini _ (by decide)).trans (h.regs.low _ (by decide))
  have ri : a.index 31=D.d.top :=
    (p.keep _ (by decide) (by decide) (by decide)).trans
      ((ini _ (by decide)).trans (h.regs.low _ (by decide)))
  have rj : b.index 32=D.d.mate :=
    (q.keep _ (by decide) (by decide) (by decide)).trans
    ((p.keep _ (by decide) (by decide) (by decide)).trans
      ((ini _ (by decide)).trans (h.regs.low _ (by decide))))
  have sa : a.index 44=slot (ParityPriceDigits.count D.u) :=
    (p.keep _ (by decide) (by decide) (by decide)).trans
      ((ini _ (by decide)).trans h.regs.startSlot)
  have sb : b.index 44=slot (ParityPriceDigits.count D.u) :=
    (q.keep _ (by decide) (by decide) (by decide)).trans sa
  have sj : seed.index 76=16 := rfl
  have got : Addressed D c := by
    refine ⟨w.value.trans (q.value.trans (p.value.trans h.values)),?_,?_,?_,?_,?_,?_⟩
    · rw [w.keep _ (by decide) (by decide) (by decide),q.keep _ (by decide) (by decide) (by decide),
        p.main,sj,j];rfl
    · rw [w.keep _ (by decide) (by decide) (by decide),q.keep _ (by decide) (by decide) (by decide),
        p.next,sj,j];rfl
    · rw [w.keep _ (by decide) (by decide) (by decide),q.main,sa,ri];unfold slot;omega
    · rw [w.keep _ (by decide) (by decide) (by decide),q.next,sa,ri];unfold slot;omega
    · rw [w.main,sb,rj];unfold slot;omega
    · rw [w.next,sb,rj];unfold slot;omega
  obtain ⟨y,g,pos,zero,mem,ix,res,v⟩ := clockRun D got
  rw [j] at r
  rw [ri] at s
  rw [rj] at t
  have fee : 1+(8*D.d.line+7+(8*D.d.top+7+(8*D.d.mate+7)))+10 ≤ 24*D.u.n+32 := by
    have hn := D.m
    have cap := D.cap
    have jlt := D.offer.line
    have ilt := D.offer.row
    have klt := D.offer.col
    omega
  have body := (straight D.sc D.u x [.lit 76 16]).seq (r.seq (s.seq t))
  refine ⟨y,(body.seq g).mono fee,pos,zero,?_,?_,?_,?_,?_⟩
  · intro i hi
    rw [ix,w.keep _ (by omega) (by omega) (by omega),
      q.keep _ (by omega) (by omega) (by omega),p.keep _ (by omega) (by omega) (by omega),ini _ (by omega)]
  · intro i hi hn
    rw [ix,w.keep _ (by omega) (by omega) hn,
      q.keep _ (by omega) (by omega) hn,p.keep _ (by omega) (by omega) hn,ini _ (by omega)]
  · exact mem.trans (w.field.trans (q.field.trans p.field))
  · exact res.trans (w.result.trans (q.result.trans p.result))
  · intro i hi
    exact (v i hi).trans (congrFun (w.value.trans (q.value.trans p.value)) i)

#print axioms addressPair
#print axioms clockBootRun
end PortChart.PriceBank
