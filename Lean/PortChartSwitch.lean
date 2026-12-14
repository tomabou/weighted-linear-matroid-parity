import PortChartBuild

/-! The charged row-major pivot setup and execution preserve the price descriptor and produce every cell of the mathematically specified pivot, including basis-external zeros. -/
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


variable {D : Job F P} {M : Nat → Nat → F}

def install : List Word := [.copy 62 38,.mul 62 60 37,.copy 63 38,.add 63 61,.copy 64 62,
   .add 64 61,.copy 65 6,.inc 65,.inc 65,.inc 65,
   .inc 65,.copy 66 65,.inc 66,.copy 67 66,.inc 67]

theorem Charted.edit (p : Charted D M x) (f : Free 51 x y) : Charted D M y :=
  ⟨p.price.keep f.ix f.val,(congrFun f.field _).trans p.zero,f.res.trans p.result,
    fun i hi j hj=>(congrFun f.field _).trans (p.data i hi j hj)⟩

def panel (D : Job F P) (M : Nat → Nat → F) (hi : i<D.N) (hj : j<D.N) : Page F :=
  ⟨D.N,D.base,D.E,i,j,M,hi,hj,D.sep⟩

theorem installed (p : Charted D M x) (hi : i<D.N) (hj : j<D.N)
    (r : x.index 60=i) (c : x.index 61=j) (nz : M i j≠0) :
    Start (panel D M hi hj) (done x install) := by
  have g := p.price.regs
  have f : Free 51 x (done x install) := safePlan _ install (by decide) (by decide)
  have q := p.edit f
  have e := g.seed.2.2.2.2
  refine ⟨⟨e,g.n,g.base,r,c,?_,?_,?_,?_,?_,?_⟩,q.zero,nz,q.data⟩
  · change (x.index 38 + x.index 60*x.index 37)=D.base+i*D.N+0
    rw [g.base,r,g.n];rfl
  · change (x.index 38 + x.index 61)=D.base+0*D.N+j
    rw [g.base,c,Nat.zero_mul,Nat.add_zero]
  · change ((x.index 38 + x.index 60*x.index 37) + x.index 61)=D.base+i*D.N+j
    rw [g.base,r,g.n,c]
  · exact congrArg (·+4) e
  · exact congrArg (·+5) e
  · exact congrArg (·+6) e

theorem installRun (p : Charted D M x) (hi : x.index 60<D.N) (hj : x.index 61<D.N) :
    Runs D.sc D.u (plan install) x (done x install) (48*(D.N*D.N)) := by
  apply (planRun _ _ _ install (by decide)).mono
  change 1+((x.index 60*(4*x.index 37+5)+3)+(1+((4*x.index 61+2)+(1+((4*x.index 61+2)+(1+(1+(1+(1+(1+(1+(1+(1+(1+(0))))))))))))))) ≤ _
  rw [p.price.regs.n]
  have h := D.times (Nat.le_of_lt hi) (Nat.le_refl D.N)
  have b := D.square
  omega

def dispatch (a b : Nat) := block [.mov 60 a,.mov 61 b] ;;ₚ plan install ;;ₚ sweep

theorem dispatchRun (p : Charted D M x) (hi : i<D.N) (hj : j<D.N)
    (r : x.index a=i) (c : x.index b=j) (hb : b<51) (nz : M i j≠0) :
    ∃ z, Runs D.sc D.u (dispatch a b) x z (96*(D.N*D.N)) ∧ Charted D (sweepEntry M i j) z := by
  let y := after D.sc x [.mov 60 a,.mov 61 b]
  have f : Free 51 x y := by
    refine ⟨?_,rfl,rfl,rfl⟩
    intro k hk
    simp only [y,after,act,key,ite_eq_right (show k≠60 by omega),ite_eq_right (show k≠61 by omega)]
  have row : y.index 60=i := r
  have col : y.index 61=j := (set_ne x (x.index a) (d:=60) (r:=b) (by omega)).trans c
  have q := p.edit f
  have start := installed q hi hj row col nz
  have init := installRun q (by rw [row];exact hi) (by rw [col];exact hj)
  obtain ⟨z,run,t⟩ := sweepRun D.sc D.u start
  have s := q.edit (safePlan (lo:=51) _ install (by decide) (by decide))
  have k : PriceInput D z := s.price.keep (fun i h=>t.keep.ix i (by omega)) t.keep.val
  refine ⟨z,((straight D.sc D.u x [.mov 60 a,.mov 61 b]).seq (init.seq run)).mono ?_,
    k,t.keep.zero,t.keep.result.trans s.result,t.data⟩
  change 2+(48*(D.N*D.N)+sweepTime D.N)≤_
  rw [sweepTime,Nat.mul_add D.N,←Nat.mul_assoc D.N 17,Nat.mul_comm D.N 17,Nat.mul_assoc 17]
  have h := D.square
  have n := D.long
  omega

theorem actualPivot {Q : Type} [LE Q] {A : Nat → Nat → F} {rs xs : List Nat} {p : Nat → Q} {q : ParityInit.Table Nat F}
    (v : ParityInit.Valid A rs xs p q) (nd : xs.Nodup) (s : Charted D q.M x)
    (hi : i<D.N) (hj : j<D.N)
    (r : x.index a=i) (c : x.index b=j) (hb : b<51) (nz : q.M i j≠0) :
    ∃ z, Runs D.sc D.u (dispatch a b) x z (96*(D.N*D.N)) ∧ Charted D (pivot q i j).M z := by
  have e : (pivot q i j).M=sweepEntry q.M i j :=
    funext fun k=>funext fun l=>pivotFormula v nd nz k l
  rw [e]
  exact dispatchRun s hi hj r c hb nz

end PortChart
