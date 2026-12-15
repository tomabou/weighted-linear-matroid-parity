import PortChartPositions

/-! Place the identity location of every logical even endpoint after the protected pivot queue. The first two pivots were physically materialized in label coordinates; all later pivots operate on fixed slots. -/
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


open TensorBlocks (Table)
variable {D : Job F P} {t : Table}

def slotScript (t : Table) : List Word :=
  [.set 51 (StencilPort.header t+16),.set 52 14,.mul 51 37 52,.add 51 4,.set 52 0,.set 53 0]
def slotStep : List Atom := [.save 51 53,.inc 51,.inc 52,.inc 53,.inc 53]
def slots (t : Table) := plan (slotScript t) ;;ₚ loop (.le 4 52) (block slotStep)

structure SlotAt (t : Table) (D : Job F P) (x : Ctrl F P) (j : Nat) (y : Ctrl F P) : Prop where
  low : Low x y
  keep : ∀ i, 100≤i → i<positions t D.u → y.index i=x.index i
  ptr : y.index 51=positions t D.u+j
  cur : y.index 52=j
  key : y.index 53=2*j
  data : ∀ i<j, y.index (positions t D.u+i)=2*i

theorem slotOpen (t : Table) (p : MapRegs D x) :
    ∃ y, Runs D.sc D.u (plan (slotScript t)) x y (61*D.N+4*count D.u+10) ∧ SlotAt t D x 0 y := by
  have f : Free 51 x (done x (slotScript t)) := safePlan _ (slotScript t) (by decide) (by rfl)
  refine ⟨_,(planRun _ _ _ (slotScript t) (by rfl)).mono ?_,f.low,
    fun i hi _=>f.ix i (.inr hi),?_,rfl,rfl,fun _ h=>by omega⟩
  · change 1+(1+((x.index 37*(4*14+5)+3)+((4*x.index 4+2)+(1+(1+0)))))≤_
    rw [p.n,p.seed.2.2.2.1];omega
  · change StencilPort.header t+16+x.index 37*14+x.index 4=_
    rw [p.n,p.seed.2.2.2.1]
    unfold positions queueBase flags archive Job.N
    omega

theorem slotNext (p : SlotAt t D x j y) :
    SlotAt t D x (j+1) (after D.sc y slotStep) := by
  let w := setI y (positions t D.u+j) (2*j)
  have e : after D.sc y slotStep=after D.sc w [.inc 51,.inc 52,.inc 53,.inc 53] := by
    rw [slotStep,after,act,p.ptr,p.key]
  rw [e]
  let z := after D.sc w [.inc 51,.inc 52,.inc 53,.inc 53]
  have hi : 100≤positions t D.u := by
    have := archiveMin t D.positive
    unfold positions queueBase flags
    omega
  have fresh (i : Nat) (h : i<51 ∨ 100≤i) (k : i<positions t D.u+j) : z.index i=y.index i := by
    simp only [z,after,act,key,ite_eq_right (show i≠51 by omega),ite_eq_right (show i≠52 by omega),
      ite_eq_right (show i≠53 by omega),w,ite_eq_right (show i≠positions t D.u+j by omega)]
  have f : Low y z := ⟨fun i h=>fresh i (.inl h) (by omega),rfl,rfl,rfl⟩
  refine ⟨p.low.trans f,fun i h k=>(fresh i (.inr h) (by omega)).trans (p.keep i h k),
    ?_,?_,?_,?_⟩
  · change w.index 51+1=_
    rw [show w.index 51=y.index 51 from ite_eq_right (by omega),p.ptr];rfl
  · change w.index 52+1=_
    rw [show w.index 52=y.index 52 from ite_eq_right (by omega),p.cur]
  · change w.index 53+1+1=_
    rw [show w.index 53=y.index 53 from ite_eq_right (by omega),p.key];omega
  · intro i h
    by_cases same : i=j
    · subst i
      simp only [after,act,key,ite_eq_right (show positions t D.u+j≠51 by omega),
        ite_eq_right (show positions t D.u+j≠52 by omega),ite_eq_right (show positions t D.u+j≠53 by omega),
        w,ite_true]
    · exact (fresh _ (by omega) (by omega)).trans (p.data i (by omega))

theorem slotsRun (t : Table) (p : MapRegs D x)
    (s : Storage t D.u D.d (phase2 D.u D.d).B x) :
    ∃ y, Runs D.sc D.u (slots t) x y (64*D.N) ∧ Low x y ∧
      Manifest t D.u D.d y ∧ Tracks t D.u (initialLabels D.u (phase2 D.u D.d).B) y := by
  obtain ⟨w,r,k⟩ := slotOpen t p
  have step : ∀ j, j<count D.u → ∀ y, SlotAt t D x j y →
      ¬test y (.le 4 52) ∧ ∃ z, Runs D.sc D.u (block slotStep) y z 5 ∧ SlotAt t D x (j+1) z := by
    intro j hj y q
    refine ⟨?_,_,straight D.sc D.u y slotStep,slotNext q⟩
    rw [test,q.cur,q.low.keep 4 (by decide),p.seed.2.2.2.1];omega
  have stop : ∀ y, SlotAt t D x (count D.u) y → test y (.le 4 52) := by
    intro y q
    rw [test,q.cur,q.low.keep 4 (by decide),p.seed.2.2.2.1];omega
  obtain ⟨y,b,f⟩ := iterate (SlotAt t D x) k step stop
  have low := archiveMin t D.positive
  have s' : Storage t D.u D.d (phase2 D.u D.d).B y := s.move
    (fun i hi l=>f.keep _ (by omega) (by unfold positions;omega))
  refine ⟨y,(r.seq b).mono ?_,f.low,s'.manifest,?_⟩
  · have n := D.positive
    have c := D.cap
    unfold Job.N
    omega
  · intro j hj
    exact ⟨(s'.status j hj).trans (Identifies.initial _ _ j hj).symm,f.data j hj⟩

end PortChart
