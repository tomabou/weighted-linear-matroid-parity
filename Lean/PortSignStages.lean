import PortSignBatch
import PortSignRows
/-! Compose the identity initialization, gate relinking, post-row signs and
actual separating-cut ledger sweeps. The control tape contains no precomputed
source map or signed output. -/
namespace PortSignInstall
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open TensorBlocks (Table)
open PortGauge.Deck (value)
open PortGauge.Cache (raw)
open PortChart.Replay (Untouched hop hopRun jumped)
open ParityPrice (Lex)
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option linter.unusedSectionVars false

variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E H J K L M N R S T U V W X Y Z : Nat}
  {g : Nat→Nat} {s : Nat→Bool} {f : Nat→Lex P} {ks ys xs : List Nat}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {w : Lex P}
open ParityPeelPass (Gate)
open ParityInstall (Tags)
variable {a : Tags Nat} {m₀ : Nat→Nat} {e : Gate Nat} {es : List (Gate Nat)}
open PortGauge.Form (Raw)
open ParityBud (sep)
variable {sets : Nat→Nat→Bool}

def applySources := block [.mov 35 26] ;;ₚ sourceAll
def applyRows := block [.mov 35 19] ;;ₚ reflectRows
def applyBills := block [.mov 35 21] ;;ₚ payAll
def perform := seed ;;ₚ applySources ;;ₚ applyRows ;;ₚ applyBills
def performFee (N m n l : Nat) :=
  (5+(N*14+1))+(1+sourceFee N m)+(1+rowFee N n)+(1+payFee N l)

theorem redirect (x : Ctrl F P) (r : Nat) (T D N : Nat) :
    Change x (setI x 35 r) T D N :=
  ⟨fun _ _ _=>set_ne _ _ (by omega),fun _ _=>rfl,rfl,rfl⟩

theorem applySourceRun (sc : Scalars P) (u : Input F P) (m : Linked x N T D U g)
    (start₀ : x.index 26=J) (lo : T+2*N≤J)
    (stop : x.index 18=J+7*es.length) (h : Gates x N a m₀ J es) :
    ∃y,Runs sc u applySources x y (1+sourceFee N es.length) ∧ Change x y T D N ∧
      Linked y N T D U (wire a m₀ g es) := by
  let z := setI x 35 (x.index 26)
  have p : Runs sc u (block [.mov 35 26]) x z 1 := straight sc u x _
  have f : Change x z T D N := redirect _ _ _ _ _
  have low := m.tune.low
  have r : Linked z N T D U g :=
    ⟨m.tune.next f,fun i hi=>(set_ne _ _ (by omega)).trans (m.refs i hi),m.bound,m.data⟩
  obtain ⟨y,c,e,d⟩ := sourceAllRun sc u r (by unfold z;rw [set_eq,start₀]) lo stop
    (h.next f low lo)
  exact ⟨y,p.seq c,f.trans e,d⟩

theorem applyRowRun (sc : Scalars P) (u : Input F P) (m : Linked x N T D U g)
    (start₀ : x.index 19=X) (lo : T+2*N≤X)
    (stop : x.index 14=X+xs.length) (labels : Raw x X xs)
    (nd : xs.Nodup) (bd : ∀i∈xs,i<N) :
    ∃y,Runs sc u applyRows x y (1+rowFee N xs.length) ∧ Change x y T D N ∧
      Links y N T g ∧ ∀i<N,raw y D i=if i∈xs then -raw x U (g i) else raw x U (g i) := by
  let z := setI x 35 (x.index 19)
  have p : Runs sc u (block [.mov 35 19]) x z 1 := straight sc u x _
  have f : Change x z T D N := redirect _ _ _ _ _
  have low := m.tune.low
  obtain ⟨y,c,e,h⟩ := reflectRun sc u (m.tune.next f) (by unfold z;rw [set_eq,start₀]) lo stop
    (rawNext labels f low lo) nd bd
  have l : Links z N T g := fun i hi=>(set_ne _ _ (by omega)).trans (m.refs i hi)
  refine ⟨y,p.seq c,f.trans (e.enlarge (by omega) (by omega) (by omega) (by omega)),
    l.keep e low (by omega),?_⟩
  intro i hi
  rw [h i,ParityPivotDual.col,show raw z D i=raw x U (g i) from m.data i hi]

theorem applyBillRun (sc : Scalars P) (u : Input F P) (m : Tuned x N T D U)
    (start₀ : x.index 21=B) (stop : x.index 18=B+7*ks.length) (lo : T+2*N≤B)
    (hi : B+7*ks.length≤D) (data : Bills x T N sets f B ks)
    (links : Links x N T g) (bd : Bounded N g) :
    ∃y,Runs sc u applyBills x y (1+payFee N ks.length) ∧ Change x y T D N ∧
      ∀i<N,raw y D i=raw x D i-sep sets f ks i (g i) := by
  let z := setI x 35 (x.index 21)
  have p : Runs sc u (block [.mov 35 21]) x z 1 := straight sc u x _
  have e : Change x z T D N := redirect _ _ _ _ _
  have low := m.low
  have l : Links z N T g := fun i h=>(set_ne _ _ (by omega)).trans (links i h)
  obtain ⟨y,c,d,h⟩ := payAllRun sc u (m.next e) (by unfold z;rw [set_eq,start₀]) stop lo
    hi (data.next e low lo hi) l bd
  exact ⟨y,p.seq c,e.trans d,h⟩

#print axioms redirect
#print axioms applySourceRun
#print axioms applyRowRun
#print axioms applyBillRun

end PortSignInstall
