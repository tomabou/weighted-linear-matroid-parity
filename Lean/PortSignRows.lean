import PortSignQuarter
/-! Raw row list traversed once. Negate exactly the column vector entries
whose labels land on the row side of the newly pivoted shelf. -/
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

open PortGauge.Form (Raw)

def single := block [.get 31 35,.mov 12 41,.inc 35] ;;ₚ hop 12 31 2 ;;ₚ
  block [.mov 13 12,.inc 13] ;;ₚ moveSign
def reflectRows := loop (.le 14 35) single
def rowFee (N m : Nat) := m*(5*N+15)+1

theorem singleRun (sc : Scalars P) (u : Input F P) (m : Tuned x N T D U)
    (cur : x.index 35=X) (read : x.index X=i) (bd : i<N) :
    ∃y,Runs sc u single x y (5*N+13) ∧ Delta x y T T (D+2*i) (D+2*i+2) ∧
      y.index 35=X+1 ∧ raw y D i= -raw x D i := by
  let v := after sc x [.get 31 35,.mov 12 41,.inc 35]
  have r : Runs sc u (block [.get 31 35,.mov 12 41,.inc 35]) x v 3 := straight sc u x _
  have q : v.index 31=i := by change x.index (x.index 35)=_;rw [cur,read]
  let z := jumped v 12 2 i
  have j : Runs sc u (hop 12 31 2) v z (i*5+2) := by
    simpa only [q] using! hopRun sc u v 12 31 2 (by decide) (by decide) (by decide)
  let w := after sc z [.mov 13 12,.inc 13]
  have p : Runs sc u (block [.mov 13 12,.inc 13]) z w 2 := straight sc u z _
  have pos : w.index 12=D+2*i := by change x.index 41+i*2=_;rw [m.out,Nat.mul_comm i]
  have pos' : w.index 13=D+2*i+1 := congrArg (·+1) pos
  obtain ⟨y,d,e⟩ := moveSignRun sc u pos pos'
  refine ⟨y,(r.seq (j.seq (p.seq d))).mono (by omega),⟨?_,e.keep,e.field,e.res⟩,?_,e.read⟩
  · intro j h _
    rw [e.idx]
    simp only [w,z,jumped,v,after,act];repeat rw [set_ne _ _ (by omega)]
  rw [e.idx];exact congrArg (·+1) cur

theorem rawNext (a : Raw x X xs) (p : Change x y T D N)
    (t : 49≤T) (hi : T+2*N≤X) : Raw y X xs := by
  induction xs generalizing X with
  | nil => trivial
  | cons i xs ih => exact ⟨(p.ix _ (by omega) (by omega)).trans a.1,ih a.2 (by omega)⟩

theorem reflectRun (sc : Scalars P) (u : Input F P) (m : Tuned x N T D U)
    (cur : x.index 35=X) (lo : T+2*N≤X) (stop : x.index 14=X+xs.length)
    (labels : Raw x X xs) (nd : xs.Nodup) (bd : ∀i∈xs,i<N) :
    ∃y,Runs sc u reflectRows x y (rowFee N xs.length) ∧ Delta x y T T D (D+2*N) ∧
      ∀i,raw y D i=ParityPivotDual.col xs (raw x D) i := by
  induction xs generalizing x X with
  | nil =>
    have done : test x (.le 14 35) := by rw [test,stop,cur];simp
    refine ⟨x,(Runs.stop sc u done single).mono (by simp [rowFee]),Delta.self _ _ _ _ _,?_⟩
    intro j; simp [ParityPivotDual.col]
  | cons i xs ih =>
    rw [List.length_cons] at stop ⊢
    have go : ¬test x (.le 14 35) := by rw [test,cur,stop];omega
    have hi := bd i (List.mem_cons_self)
    obtain ⟨z,r,e,j,a⟩ := singleRun sc u m cur labels.1 hi
    have edit : Change x z T D N := e.enlarge (by omega) (by omega) (by omega) (by omega)
    have low := m.low
    have d := List.nodup_cons.mp nd
    obtain ⟨y,b,q,p⟩ := ih (m.next edit) j (by omega)
      (by rw [e.ix 14 (by omega) (by omega),stop];omega)
      (rawNext labels.2 edit low (by omega)) d.2 (fun k hk=>bd k (List.mem_cons_of_mem _ hk))
    refine ⟨y,(Runs.again go r b).mono (by unfold rowFee;rw [Nat.succ_mul xs.length];omega),
      ⟨fun k h t=>(q.ix k h t).trans (e.ix k h t),
        fun k h=>(q.val k h).trans (e.val k (by omega)),q.field.trans e.field,q.res.trans e.res⟩,?_⟩
    intro k
    rw [p k]
    by_cases eq : k=i
    · subst k;simp [ParityPivotDual.col,d.1,a]
    simp [ParityPivotDual.col,eq,e.price (D:=D) (i:=k) (by omega)]

#print axioms singleRun
#print axioms rawNext
#print axioms reflectRun

end PortSignInstall
