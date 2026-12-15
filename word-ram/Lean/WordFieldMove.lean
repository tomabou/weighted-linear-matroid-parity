import WordFieldRelocated
import StencilBufferIO
/-! One streaming copy reserves a second N-square block, making the
host index arena independent of the input height. Source zero is not
assumed in scratch register 0: it is generated from the erased cell E. -/
namespace WordRAM.FieldCPU
open Ordinary Native ParityCode Lean.Grind ParityRectRun
open Address (price static Bounded)
open RollCode (pack Tape)
set_option maxHeartbeats 2000000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {b f n j k pc : Nat} {sc : Scalars P} {u : Input F P}
  {C : Codec F f} {H : File b} {weights : Ix b→ Word b}
  {x y z : Ctrl F P} {q : List Code} {o : Out b f}


namespace Gauss
open StencilCode
open PortChart (Job)
open StencilPort (header)
open StencilStartup (directory)
open RollCode (setI setF)
variable {D : Job F P} {T : TensorBlocks.Table} {X Y Z : Tape F} {A B N i j m ret : Nat}

def prime : List Atom := [.mul 6 6,.mov 0 37,.mov 1 41,.mov 9 39,.mov 21 39]
def cellCopy : List Atom := [.store 21 38,.inc 21,.inc 38]
def moveChart := block prime ;;ₜ .loop 38 39 (block cellCopy)
def high (D : Job F P) := D.base+D.N*D.N

structure Written (D : Job F P) (X Y : Tape F) (i : Nat) : Prop where
  room : Y.ix 0=D.N
  logical : Y.ix 1=D.u.n
  start : Y.ix 9=high D
  dst : Y.ix 21=high D+i
  src : Y.ix 38=D.base+i
  last : Y.ix 39=high D
  fixed : ∀ j,42≤j → Y.ix j=X.ix j
  zero : Y.mem 0=0
  lower : ∀ j,0<j → j<high D → Y.mem j=X.mem j
  done : ∀ j,j<i → Y.mem (high D+j)=X.mem (D.base+j)

theorem copy (a : Mapped D X) :
    ∃ Y, Runs moveChart X Y (5+ (D.N*D.N*5+1)) ∧ Written D X Y (D.N*D.N) := by
  have pos : 0<D.base:=by unfold Job.base;omega
  have start : Written D X (after X prime) 0 := by
    refine ⟨a.size,a.logical,a.dest,a.dest,a.base,a.dest,?_,?_,?_,fun _ l=>by omega⟩
    · intro j hj;simp [prime,after,act,setI,setF,ParityMachine.put,
        show j≠0 by omega,show j≠1 by omega,show j≠9 by omega,show j≠21 by omega]
    · change X.mem (X.ix 6)*X.mem (X.ix 6)=0
      rw [a.endAt,a.zero,Lean.Grind.Semiring.zero_mul]
    intro j hj _;exact ite_eq_right (by omega)
  obtain ⟨Y,run,h⟩:=iterate (i:=38) (j:=39) (body:=block cellCopy)
    (n:=D.N*D.N) (k:=3) (fun i Y=>Written D X Y i) start (by
      intro i hi Y h
      have above : D.base+i<high D:=by unfold high;omega
      have dst : 0<Y.ix 21:=by rw [h.dst];unfold high;omega
      refine ⟨by rw [h.src,h.last];exact above,_,straight Y _,h.room,h.logical,h.start,
        ?_,?_,h.last,?_,?_,?_,?_⟩
      · exact congrArg Nat.succ h.dst
      · exact congrArg Nat.succ h.src
      · intro j hj
        simpa [cellCopy,after,act,setI,setF,ParityMachine.put,show j≠38 by omega,
          show j≠21 by omega] using h.fixed j hj
      · exact (ite_eq_right (by omega : 0≠Y.ix 21)).trans h.zero
      · intro j hj jl
        exact (ite_eq_right (by rw [h.dst];omega : j≠Y.ix 21)).trans (h.lower j hj jl)
      intro j hj
      change ParityMachine.put Y.mem (Y.ix 21) (Y.mem 0+Y.mem (Y.ix 38)) _=_
      rw [h.dst,h.src,ParityMachine.put]
      by_cases eq : j=i
      · rw [eq,ite_eq_left rfl,h.zero,Lean.Grind.AddCommMonoid.zero_add,h.lower _ (by omega) above]
      rw [ite_eq_right (by omega)]
      exact h.done j (by omega)) (by
      intro Y h;rw [h.last,h.src];exact Nat.le_refl _)
  exact ⟨_,(straight X prime).seq run,h⟩

theorem chart (a : Mapped D X) (r : D.reserve=RollRoute.reserve T)
    (l : D.header=header T) (w : Written D X Y (D.N*D.N)) :
    StencilStartup.Chart T D.u.n (high D) (PortPivot.phase2 D.u D.d).M Y := by
  refine ⟨D.positive,w.room,w.logical,w.start,w.dst,?_,?_,?_⟩
  · rw [←r];unfold high Job.base;omega
  · rw [←l];unfold high Job.base Job.N;omega
  intro i hi j hj
  change i<D.N at hi
  change j<D.N at hj
  change Y.mem (high D+i*D.N+j)=_
  rw [Nat.add_assoc,w.done _ (by
    have := Nat.mul_le_mul_right D.N (show i+1≤D.N from hi)
    rw [Nat.add_mul,Nat.one_mul] at this;omega),←Nat.add_assoc]
  exact a.chart i hi j hj

theorem gap (D : Job F P) (l : D.header=header T) :
    64≤directory T D.u.n+11*D.N ∧ directory T D.u.n+64*D.N≤high D := by
  have n:=D.positive
  have big : 64*D.N≤D.N*D.N := Nat.mul_le_mul_right _ (by unfold Job.N;omega)
  unfold directory
  change 64≤header T+8+3*D.N+11*D.N ∧ header T+8+3*D.N+64*D.N≤high D
  have pos:64≤D.N:=by unfold Job.N;omega
  unfold high Job.base;omega

#print axioms copy
#print axioms chart
#print axioms gap
end Gauss
end WordRAM.FieldCPU
