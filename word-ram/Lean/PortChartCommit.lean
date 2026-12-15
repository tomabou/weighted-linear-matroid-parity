import PortChartScore

/-! Publish a descriptor to its two disjoint high index banks, carry the winning orientation and advance all scan pointers. -/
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

structure Cursor (D : Job F P) (j : Nat) (x : Ctrl F P) : Prop where
  reg : MapRegs D x
  line : x.index 51=j
  left : x.index 52=2*j
  right : x.index 53=2*j+1
  gatePtr : x.index 54=D.coef+j
  kindPtr : x.index 55=D.coef+count D.u+j

structure Prefix (D : Job F P) (j : Nat) (x : Ctrl F P) : Prop where
  regs : Cursor D j x
  raw : Raw D x
  zero : x.field D.E=0
  future : ∀ a, D.coef+j ≤ a → x.field a=0
  coef : ∀ k < j, x.field (D.coef+k)=PortPivot.amount D.u k
  gate : ∀ k < j, x.index (D.coef+k)=PortPivot.gate D.u k
  kind : ∀ k < j, x.index (D.coef+count D.u+k)=D.kind k
  best : D.d.line<j → x.index 49=lead D.u D.d.line ∧ x.index 50=trail D.u D.d.line
  val : x.value=D.x.value
  res : x.result=D.x.result

structure Queued (D : Job F P) (x : Ctrl F P) (j : Nat) (y : Ctrl F P) : Prop where
  ix : ∀ i, (i<49 ∨ 51≤i ∧ i<73 ∨ 100≤i) → y.index i=x.index i
  val : y.value=x.value
  res : y.result=x.result
  field : y.field=put x.field (D.coef+j) (PortPivot.amount D.u j)
  gate : y.index 76=PortPivot.gate D.u j
  kind : y.index 79=D.kind j
  best : D.d.line<j+1 → y.index 49=lead D.u D.d.line ∧ y.index 50=trail D.u D.d.line

def choose := equal 51 30 (block [.mov 49 80,.mov 50 81]) skip

theorem chooseRun (p : Prefix D j x) (s : Scored D x j y) :
    ∃ z, Runs D.sc D.u choose y z 4 ∧ Queued D x j z := by
  have a : y.index 51=j := (s.ix 51 (by decide)).trans p.regs.line
  have b : y.index 30=D.d.line := (s.ix 30 (by decide)).trans (p.regs.reg.low 30 (by decide))
  by_cases eq : j=D.d.line
  · refine ⟨_,(Runs.eq (i:=51) (j:=30) (a.trans (eq.trans b.symm))
        (straight D.sc D.u y [.mov 49 80,.mov 50 81]) skip).mono (by decide),
      ?_,s.val,s.res,s.field,s.gate,s.kind,?_⟩
    · intro i h
      simp only [after,act,key,ite_eq_right (show i≠49 by omega),ite_eq_right (show i≠50 by omega)]
      exact s.ix i (by omega)
    · intro _
      rw [←eq]
      exact ⟨s.lead,s.trail⟩
  · refine ⟨_,(Runs.ne (i:=51) (j:=30) (by omega) (Runs.skip D.sc D.u y)
      (block [.mov 49 80,.mov 50 81])).mono (by decide),
      fun i h=>s.ix i (by omega),s.val,s.res,s.field,s.gate,s.kind,?_⟩
    intro h
    obtain ⟨l,r⟩ := p.best (by omega)
    exact ⟨(s.ix 49 (by decide)).trans l,(s.ix 50 (by decide)).trans r⟩

def storeTags (D : Job F P) (j : Nat) (y : Ctrl F P) :=
  setI (setI y (D.coef+j) (gate D.u j)) (D.coef+count D.u+j) (D.kind j)

theorem storeRun (p : Prefix D j x) (s : Queued D x j y) :
    Runs D.sc D.u (block [.save 54 76,.save 55 79]) y (storeTags D j y) 2 := by
  have a := (s.ix 54 (by decide)).trans p.regs.gatePtr
  have b := (s.ix 55 (by decide)).trans p.regs.kindPtr
  have e : after D.sc y [.save 54 76,.save 55 79] = storeTags D j y := by
    simp only [after,act,a,s.gate,key,ite_eq_right (show 55≠D.coef+j by unfold Job.coef;omega),
      ite_eq_right (show 79≠D.coef+j by unfold Job.coef;omega),b,s.kind,storeTags]
  rw [←e];exact straight _ _ _ _

def advancePair : List Word := [.inc 51,.inc 52,.inc 52,.inc 53,.inc 53,.inc 54,.inc 55]
def nextPair (D : Job F P) (j : Nat) (y : Ctrl F P) := done (storeTags D j y) advancePair

theorem nextPrefix (p : Prefix D j x) (s : Queued D x j y) (hj : j<count D.u) :
    Prefix D (j+1) (nextPair D j y) := by
  have low (i : Nat) (h : i < 100) : (storeTags D j y).index i = y.index i := by
    simp only [storeTags,key,ite_eq_right (show i≠D.coef+j by unfold Job.coef;omega),
      ite_eq_right (show i≠D.coef+count D.u+j by unfold Job.coef;omega)]
  have off (i : Nat) (h : i < 51 ∨ 100 ≤ i) :
      (nextPair D j y).index i=(storeTags D j y).index i :=
    (safePlan (lo:=51) _ advancePair (by decide) (by decide)).ix i h
  have reg (i : Nat) (h : 51≤i ∧ i<73) : (storeTags D j y).index i=x.index i :=
    (low i (by omega)).trans (s.ix i (by omega))
  have m := p.regs.reg.move (y:=nextPair D j y)
    (fun i hi => (off i (by omega)).trans ((low i (by omega)).trans (s.ix i (by omega))))
  have q : Cursor D (j+1) (nextPair D j y) := by
    refine ⟨m,?_,?_,?_,?_,?_⟩
    · exact congrArg (·+1) ((reg 51 (by decide)).trans p.regs.line)
    · change (storeTags D j y).index 52+1+1=_
      rw [reg 52 (by decide),p.regs.left];omega
    · change (storeTags D j y).index 53+1+1=_
      rw [reg 53 (by decide),p.regs.right];omega
    · exact congrArg (·+1) ((reg 54 (by decide)).trans p.regs.gatePtr)
    · exact congrArg (·+1) ((reg 55 (by decide)).trans p.regs.kindPtr)
  have field : (nextPair D j y).field=put x.field (D.coef+j) (PortPivot.amount D.u j) := s.field
  have values : (nextPair D j y).value=D.x.value := s.val.trans p.val
  have res : (nextPair D j y).result=D.x.result := s.res.trans p.res
  refine ⟨q,?_,?_,?_,?_,?_,?_,?_,values,res⟩
  · intro i hi k hk
    have := D.rawLimit hi hk
    rw [field,put,ite_eq_right (by unfold Job.coef;omega),p.raw i hi k hk]
  · rw [field,put,ite_eq_right (by unfold Job.coef;omega),p.zero]
  · intro a ha
    rw [field,put,ite_eq_right (by omega),p.future a (by omega)]
  · intro k hk
    rw [field,put]
    split
    · have e : k=j := by omega
      rw [e]
    · exact p.coef k (by omega)
  · intro k hk
    have l : 100≤D.coef+k := by unfold Job.coef;omega
    rw [off _ (.inr l),storeTags,key,ite_eq_right (by omega),key]
    split
    · have e : k=j := by omega
      rw [e]
    · rw [s.ix _ (by omega),p.gate k (by omega)]
  · intro k hk
    have l : 100≤D.coef+count D.u+k := by unfold Job.coef;omega
    rw [off _ (.inr l),storeTags,key]
    split
    · have e : k=j := by omega
      rw [e]
    · rw [key,ite_eq_right (by omega),s.ix _ (by omega),p.kind k (by omega)]
  · intro h
    rw [off 49 (by decide),low 49 (by decide),off 50 (by decide),low 50 (by decide)]
    exact s.best h

def processPair :=
  trackPair ;;ₚ score ;;ₚ choose ;;ₚ block [.save 54 76,.save 55 79] ;;ₚ plan advancePair

theorem processRun (p : Prefix D j x) (hj : j<count D.u) :
    ∃ z, Runs D.sc D.u processPair x z (trackTime D.u.m D.N+20) ∧ Prefix D (j+1) z := by
  obtain ⟨u,r,t⟩ := trackRun p.regs.reg p.regs.left p.regs.right hj p.raw
  obtain ⟨v,w,s⟩ := scoreRun t p.regs.left p.regs.right p.regs.gatePtr hj p.raw (p.future _ (Nat.le_refl _))
  obtain ⟨y,k,h⟩ := chooseRun p s
  have step : Runs D.sc D.u (plan advancePair) (storeTags D j y) (nextPair D j y) 7 :=
    planRun _ _ _ advancePair (by decide)
  exact ⟨_,(r.seq (w.seq (k.seq ((storeRun p h).seq step)))).mono (by omega),nextPrefix p h hj⟩

end PortChart
