import PortChartGaugeFileBoot
import PortOwnerFloor
/-! An exact unary landing command computes the child-row, lookup and doorway bases at 6, 7 and 8 times the square of the physical dimension. The fixed source register is recovered from the actual Ready Registry. -/
namespace PortOwnerView
open Lean.Grind ParityCode ParityPrice ParityMachine
open ForestLine.Executable (Book Desk Frontline Shelf)
open PortChart.Exit (Books Network)
open PortBill (physical)
open TensorBlocks (Table)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {R N k i j l : Nat}
  {a d a₁ d₁ : Desk F P} {ms ds ms₁ ds₁ : Nat→Option Nat} {x y : Ctrl F P}
  {w v : Books P}


open PortChart hiding physical
open PortChart.Replay (hop hopRun jumped Untouched)
open PortGauge.Trim.Yard (runUp runUpRun vault)
open PortGauge.Trim.Yard.Files (rootCell)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortScanArena (Arena)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {z : Ctrl F P} {V H D C S M A B E L T n r : Nat}

namespace Machine

def setup (t : Table) := (PortRole.recover t ;;ₚ runUp 35 36 1 298) ;;ₚ
  block [.get 30 35,.mov 31 30,.mov 32 30,.inc 35,.inc 35,.lit 34 0]

structure Begin (x : Ctrl F P) (R N V : Nat) : Prop where
  dim : x.index 1=N
  ptr : x.index 35=index R N
  left : x.index 30=V
  mid : x.index 31=V
  last : x.index 32=V
  first : x.index 34=0

theorem setupRun (sc : Scalars P) (sp : PortFreshBank.Space t u x) (a : Arena t u R x)
    (reg : Registry x (physical u.n) R V n) (dim : x.index 1=physical u.n)
    (wide : 64≤physical u.n) :
    ∃y,Runs sc u (setup t) x y (900*physical u.n) ∧ Untouched x y 10 48 ∧
      Begin y R (physical u.n) V := by
  obtain ⟨m,p,f,addr,_⟩:=PortRole.recoverRun sc sp
  obtain ⟨z,q,e⟩:=runUpRun sc u m 35 36 1 298 (by decide) (by unfold PortGauge.Trim.Yard.guard;omega)
    (by decide) (by decide)
  rw [f.same 1 (by decide),dim] at q e
  have o : z.index 35=rootCell R (physical u.n) := by
    rw [e.out,addr,a.first,rootCell,Nat.mul_comm _ 298]
  have v : z.index (z.index 35)=V := by
    rw [o,e.kept _ (by unfold rootCell;omega) (by unfold rootCell;omega),
      f.same _ (by unfold rootCell;omega)]
    exact reg.base
  let y:=setI (setI (setI (setI (setI (setI z 30 (z.index (z.index 35))) 31 V)
    32 V) 35 (z.index 35+1)) 35 (z.index 35+1+1)) 34 0
  have c : Runs sc u (block [.get 30 35,.mov 31 30,.mov 32 30,.inc 35,.inc 35,.lit 34 0])
      z y 6 := by
    have eq : after sc z [.get 30 35,.mov 31 30,.mov 32 30,.inc 35,.inc 35,.lit 34 0]=y := by
      simp [after,act,setI,put,y,v]
    rw [←eq];exact straight sc u z _
  have keep (i : Nat) (h : i<10 ∨ 48<i) : y.index i=x.index i := by
    unfold y
    repeat rw [set_ne _ _ (by omega)]
    exact (e.kept _ (by omega) (by omega)).trans (f.same _ (by omega))
  refine ⟨y,((p.seq q).seq c).mono ?_,⟨keep,e.field.trans f.field,e.val.trans f.val,e.res.trans f.res⟩,
    ⟨(keep _ (by decide)).trans dim,?_,?_,?_,?_,?_⟩⟩
  · unfold PortScanMeta.fee;omega
  all_goals rw [o] at v; unfold rootCell at v; simp [y,setI,put,v,o,index,rootCell] <;> omega

def jump := ((hop 30 1 6 ;;ₚ hop 31 1 7) ;;ₚ hop 32 1 8) ;;ₚ block [.inc 34]
def launch := loop (.le 1 34) jump
def fixed (i : Nat) := i≠11 ∧ i≠30 ∧ i≠31 ∧ i≠32 ∧ i≠34

structure Here (x y : Ctrl F P) (N V j : Nat) : Prop where
  left : y.index 30=V+6*(N*j)
  mid : y.index 31=V+7*(N*j)
  last : y.index 32=V+8*(N*j)
  cur : y.index 34=j
  keep : ∀i,fixed i→y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem launchRun (sc : Scalars P) (u : Input F P) (b : Begin x R N V) :
    ∃y,Runs sc u launch x y (N*(30*N+7+2)+1) ∧ Here x y N V N := by
  refine iterate (fun j y=>Here x y N V j) ?_ ?_ ?_
  · exact ⟨by simpa using b.left,by simpa using b.mid,by simpa using b.last,
      b.first,fun _ _=>rfl,rfl,rfl,rfl⟩
  · intro j l y h
    have d:=(h.keep 1 (by unfold fixed;decide)).trans b.dim
    have a:=hopRun sc u y 30 1 6 (by decide) (by decide) (by decide)
    rw [d] at a
    let y₁:=jumped y 30 6 N
    have d₁ : y₁.index 1=N := by unfold y₁;rw [jumped,set_ne _ _ (by decide),set_ne _ _ (by decide),d]
    have q:=hopRun sc u y₁ 31 1 7 (by decide) (by decide) (by decide)
    rw [d₁] at q
    let y₂:=jumped y₁ 31 7 N
    have d₂ : y₂.index 1=N := by unfold y₂;rw [jumped,set_ne _ _ (by decide),set_ne _ _ (by decide),d₁]
    have p:=hopRun sc u y₂ 32 1 8 (by decide) (by decide) (by decide)
    rw [d₂] at p
    let y₃:=jumped y₂ 32 8 N
    have c:=straight sc u y₃ [.inc 34]
    have total : Runs sc u jump y (setI y₃ 34 (y₃.index 34+1)) (30*N+7) :=
      (((a.seq q).seq p).seq c).mono (by simp;omega)
    refine ⟨by rw [test,h.cur,d];omega,_,total,?_,?_,?_,?_,?_,h.field,h.val,h.res⟩
    · simp [y₃,y₂,y₁,jumped,setI,put,h.left,Nat.mul_succ];omega
    · simp [y₃,y₂,y₁,jumped,setI,put,h.mid,Nat.mul_succ];omega
    · simp [y₃,y₂,y₁,jumped,setI,put,h.last,Nat.mul_succ];omega
    · simp [y₃,y₂,y₁,jumped,setI,put,h.cur]
    intro i hi
    have hs:=h.keep _ hi
    unfold fixed at hi
    unfold y₃ y₂ y₁ jumped
    repeat rw [set_ne _ _ (by omega)]
    exact hs
  intro y h
  rw [test,h.cur,h.keep 1 (by unfold fixed;decide),b.dim];exact Nat.le_refl _

#print axioms setupRun
#print axioms launchRun
end Machine

end PortOwnerView

