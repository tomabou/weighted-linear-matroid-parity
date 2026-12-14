import PortChartCopy

/-! Physically realize the masked stage. Every row address, including A+root(i)*N, is generated in the register machine by counted loops. -/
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

def rowScript : List Word := [.set 52 0,.set 53 0,.mul 53 51 43,.copy 54 53,.inc 54,
   .copy 55 40,.copy 58 42,.add 58 51,.add 58 51,.copy 56 38,
   .mul 56 58 37,.copy 57 56,.inc 57]

structure RowAt (D : Job F P) (a : Nat) (x : Ctrl F P) : Prop where
  safe : Shield D x
  seen : Marks D x a 0
  row : x.index 51=a

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem Free.down {k i : Nat} (h : Free k x y) (l : i≤k) : Free i x y :=
  ⟨fun i hi=>h.ix i (by omega),h.field,h.val,h.res⟩

theorem startRow (p : RowAt D a x) : CopyAt D a 0 (done x rowScript) := by
  have f : Free 52 x (done x rowScript) := safePlan _ rowScript (by decide) (by decide)
  have g := p.safe.price.regs
  have e : x.index 42+x.index 51+x.index 51=root D.u a := by
    rw [g.real,p.row];have := D.launch;unfold root;omega
  refine ⟨p.safe.edit (f.down (by decide)),p.seen.edit f.field,(f.ix 51 (by decide)).trans p.row,
    rfl,?_,?_,g.coef,?_,?_⟩
  · change (0 + x.index 51*x.index 43)=_
    rw [p.row,g.span];simp [loc]
  · change ((0 + x.index 51*x.index 43)+1)=_
    rw [p.row,g.span];simp [loc]
  · change (x.index 38 + ((x.index 42 + x.index 51) + x.index 51)*x.index 37)=_
    rw [e,g.base,g.n];rfl
  · change ((x.index 38 + ((x.index 42 + x.index 51) + x.index 51)*x.index 37)+1)=_
    rw [e,g.base,g.n];rfl

theorem Job.square (D : Job F P) : D.N ≤ D.N*D.N := by
  simpa using Nat.mul_le_mul_right D.N D.long

theorem Job.times (D : Job F P) (l : i≤D.N) (m : j≤D.N) :
    i*(4*j+5) ≤ 9*(D.N*D.N) := by
  have h := Nat.mul_le_mul l (show 4*j+5≤4*D.N+5 by omega)
  rw [Nat.mul_add D.N,←Nat.mul_assoc D.N 4,Nat.mul_comm D.N 4,Nat.mul_assoc 4] at h
  have := D.square
  omega

theorem rowScriptRun (p : RowAt D a x) (ha : a<D.u.m) :
    Runs D.sc D.u (plan rowScript) x (done x rowScript) (48*(D.N*D.N)) := by
  apply (planRun D.sc D.u x rowScript (by decide)).mono
  change 1+(1+((x.index 51*(4*x.index 43+5)+3)+(1+(1+(1+(1+((4*x.index 51+2)+((4*x.index 51+2)+(1+((((x.index 42 + x.index 51) + x.index 51)*(4*x.index 37+5)+3)+(1+(1+(0))))))))))))) ≤ _
  have g := p.safe.price.regs
  have e : x.index 42+x.index 51+x.index 51=root D.u a := by
    rw [g.real,p.row];have := D.launch;unfold root;omega
  rw [e,g.span,g.n,p.row]
  have u : a≤D.N := by have := D.rootBound ha;unfold root at *;omega
  have h := D.times u D.dim
  have l := D.times (Nat.le_of_lt (D.rootBound ha)) (Nat.le_refl D.N)
  have sq := D.square
  have n := D.long
  omega

def rowCopy := plan rowScript ;;ₚ loop (.le 4 52) copyPair ;;ₚ block [.inc 51]

theorem rowCopyRun (p : RowAt D a x) (ha : a<D.u.m) :
    ∃ y, Runs D.sc D.u rowCopy x y (66*(D.N*D.N)) ∧ RowAt D (a+1) y := by
  have step : ∀ j, j<count D.u → ∀ y, CopyAt D a j y →
      ¬test y (.le 4 52) ∧ ∃ z, Runs D.sc D.u copyPair y z 13 ∧ CopyAt D a (j+1) z := by
    intro j hj y q
    refine ⟨?_,copyRun q ha hj⟩
    rw [test,q.col,q.safe.price.regs.seed.2.2.2.1];omega
  have stop : ∀ y, CopyAt D a (count D.u) y → test y (.le 4 52) := by
    intro y q
    rw [test,q.col,q.safe.price.regs.seed.2.2.2.1];omega
  obtain ⟨y,r,g⟩ := iterate (CopyAt D a) (startRow p) step stop
  have f : Free 51 y (after D.sc y [.inc 51]) :=
    ⟨fun i hi=>ite_eq_right (by omega),rfl,rfl,rfl⟩
  refine ⟨_,((rowScriptRun p ha).seq (r.seq (straight D.sc D.u y [.inc 51]))).mono ?_,
    g.safe.edit f,g.seen.close.edit f.field,congrArg (·+1) g.row⟩
  have h := D.square
  have n := D.long
  have w : count D.u ≤ D.N := by have := D.cap;unfold Job.N;omega
  simp only [List.length_cons,List.length_nil]
  omega

def makeStage := block [.lit 51 0] ;;ₚ loop (.le 0 51) rowCopy

structure Charted (D : Job F P) (M : Nat → Nat → F) (x : Ctrl F P) : Prop where
  price : PriceInput D x
  zero : x.field D.E=0
  result : x.result=D.x.result
  data : ∀ i<D.N, ∀ j<D.N, x.field (D.base+i*D.N+j)=M i j

theorem stageRun (h : Prepared D x) :
    ∃ y, Runs D.sc D.u makeStage x y (70*(D.u.m*D.N*D.N)) ∧ Charted D (stage D.u).M y := by
  have f : Free 51 x (after D.sc x [.lit 51 0]) :=
    ⟨fun i hi=>ite_eq_right (by omega),rfl,rfl,rfl⟩
  have s : RowAt D 0 (after D.sc x [.lit 51 0]) :=
    ⟨h.shield.edit f,h.marks.edit f.field,rfl⟩
  have step : ∀ i, i<D.u.m → ∀ y, RowAt D i y →
      ¬test y (.le 0 51) ∧ ∃ z, Runs D.sc D.u rowCopy y z (66*(D.N*D.N)) ∧ RowAt D (i+1) z := by
    intro i hi y q
    refine ⟨?_,rowCopyRun q hi⟩
    rw [test,q.row,q.safe.price.regs.seed.1];omega
  have stop : ∀ y, RowAt D D.u.m y → test y (.le 0 51) := by
    intro y q
    rw [test,q.row,q.safe.price.regs.seed.1];omega
  obtain ⟨y,r,g⟩ := iterate (RowAt D) s step stop
  refine ⟨y,((straight D.sc D.u x [.lit 51 0]).seq r).mono ?_,
    g.safe.price,g.safe.zero,g.safe.result,g.seen.all⟩
  have n := D.long
  have p := D.legal.1
  have b : D.u.m≤D.u.m*(D.N*D.N) := by
    simpa using Nat.mul_le_mul_left D.u.m (show 1≤D.N*D.N by have := D.square;omega)
  simp only [List.length_cons,List.length_nil]
  rw [Nat.mul_add D.u.m,←Nat.mul_assoc D.u.m 66,Nat.mul_comm D.u.m 66,Nat.mul_assoc 66,
    Nat.mul_assoc D.u.m D.N]
  omega

end PortChart
