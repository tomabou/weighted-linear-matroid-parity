import WordAuditTick
import Mathlib.Tactic.Ring

/-! The release comparison and registration subledger is truly
N² ceil(sqrt N) polylog once its physical local bills are discharged.
This result does not charge the other instructions of Source.solve. -/
namespace WordAudit
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
open WordRAM
open FiveIndexCost (depth)

theorem two_query_cost (r w : Nat) : queryCost r w 2 = 8+119*r+43*w := by
  unfold queryCost quadCost inspectCost
  omega

theorem planned_rate {n s l d r w m k : Nat}
    (hn : 1 ≤ n) (hs : 1 ≤ s) (hl : 1 ≤ l)
    (rle : r ≤ s) (wle : w ≤ s) (box : s*s ≤ 4*n)
    (mle : m ≤ n*l) (kle : k+1 ≤ l) (dle : d ≤ l)
    (dep : depth (6*n) ≤ l) :
    rate n d r w m k ≤ 3935*(n*s*l*l*l) := by
  have q : queryCost r w 2 ≤ 170*s := by rw [two_query_cost]; omega
  have grow (a : Nat) : a ≤ a*l := by simpa using Nat.mul_le_mul_left a hl
  have growS (a : Nat) : a ≤ a*s := by simpa using Nat.mul_le_mul_left a hs
  have nL : l ≤ n*l := by simpa using Nat.mul_le_mul_right l hn
  have nS : 1 ≤ n*s := Nat.mul_pos hn hs
  have mult4 : 4 ≤ n*s*l*l*4 := by
    calc 4 = 1*4 := rfl
      _ ≤ n*s*4 := Nat.mul_le_mul_right 4 nS
      _ ≤ n*s*l*l*4 := Nat.mul_le_mul_right 4 (le_trans (grow (n*s)) (grow _))
  have a : WordBudget.insert (r*w) r m (k+1) ≤ 6*(n*s*l*l) := by
    have one : r*w*(k+1) ≤ 4*(n*s*l*l) := calc
      _ ≤ (4*n)*l := Nat.mul_le_mul (le_trans (Nat.mul_le_mul rle wle) box) kle
      _ ≤ 4*(n*s*l*l) := by
        rw [Nat.mul_assoc]
        apply Nat.mul_le_mul_left
        calc n*l ≤ (n*s)*l := Nat.mul_le_mul_right l (growS n)
          _ ≤ _ := grow _
    have add : m*(k+1)+(k+1)*(k+1) ≤ 2*(n*l*l) := by
      have x := Nat.mul_le_mul mle kle
      have y := Nat.mul_le_mul (le_trans kle nL) kle
      omega
    have two : r*(m*(k+1)+(k+1)*(k+1)) ≤ 2*(n*s*l*l) := calc
      _ ≤ s*(2*(n*l*l)) := Nat.mul_le_mul rle add
      _ = _ := by ring
    unfold WordBudget.insert
    omega
  have ins := le_trans (register_price r w m k)
    (Nat.add_le_add_left (Nat.mul_le_mul_left 34 a) 4)
  have hIns : insertCost r w m k ≤ 208*(n*s*l*l) := by
    rw [show n*s*l*l*4 = 4*(n*s*l*l) by ring] at mult4
    omega
  have hLane : lane n r w ≤ 1023*(n*s*l) := by
    unfold lane
    have qfee := Nat.mul_le_mul (Nat.mul_le_mul_left (6*n) dep) q
    rw [show 6*n*l*(170*s) = 1020*(n*s*l) by ring] at qfee
    have df : (depth (6*n)+2)*n ≤ 3*(n*s*l) := calc
      _ ≤ (3*l)*n := Nat.mul_le_mul_right n (by omega)
      _ = 3*(n*l) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right l (growS n))
    omega
  have hreg := Nat.mul_le_mul (show 8+6*d ≤ 14*l by omega) hIns
  rw [show 14*l*(208*(n*s*l*l)) = 2912*(n*s*l*l*l) by ring] at hreg
  have hlift := Nat.mul_le_mul_left 1023 (le_trans (grow (n*s*l)) (grow (n*s*l*l)))
  unfold rate
  omega

def blockWidth (n : Nat) := n.sqrt+1
def blockCount (n : Nat) := (n + blockWidth n - 1) / blockWidth n

theorem blockDims {n : Nat} (hn : 1 ≤ n) :
    let s := blockWidth n
    let r := blockCount n
    1 ≤ s ∧ r ≤ s ∧ n ≤ r*s ∧ s*s ≤ 4*n := by
  intro s r
  have hs : 1 ≤ s := by unfold s blockWidth; omega
  have hsq : n < s*s := Nat.lt_succ_sqrt n
  have up : r ≤ s := by
    unfold r blockCount
    change (n+s-1)/s ≤ s
    apply (Nat.div_le_iff_le_mul hs).mpr
    omega
  have cover : n ≤ r*s := by
    by_cases ok : n ≤ r*s
    · exact ok
    have v : (r+1)*s ≤ n+s-1 := by rw [Nat.add_mul,Nat.one_mul]; omega
    have z := (Nat.le_div_iff_mul_le hs).mpr v
    change r+1 ≤ r at z
    omega
  refine ⟨hs,up,cover,?_⟩
  have rootpos : 1 ≤ n.sqrt := by
    have x := Nat.lt_succ_sqrt n
    by_cases z : n.sqrt = 0
    · rw [z] at x
      omega
    omega
  have s2 : s ≤ 2*n.sqrt := by unfold s blockWidth; omega
  calc s*s ≤ (2*n.sqrt)*(2*n.sqrt) := Nat.mul_le_mul s2 s2
    _ = 4*(n.sqrt*n.sqrt) := by ring
    _ ≤ 4*n := Nat.mul_le_mul_left 4 (Nat.sqrt_le n)

theorem release_subledger {n l d m k fee : Nat}
    (hn : 1 ≤ n) (hl : 1 ≤ l) (mle : m ≤ n*l)
    (kle : k+1 ≤ l) (dle : d ≤ l) (dep : depth (6*n) ≤ l)
    (billed : fee ≤ rate n d (blockCount n) (blockWidth n) m k * (76*n)) :
    fee ≤ 299060*(n*n*blockWidth n*l*l*l) := by
  obtain ⟨wpos,rle,_,sq⟩ := blockDims hn
  have b := planned_rate hn wpos hl rle (Nat.le_refl _) sq mle kle dle dep
  refine le_trans billed (le_trans (Nat.mul_le_mul_right _ b) ?_)
  apply Nat.le_of_eq
  ring

open Lean.Grind ParityCode
open PortController (grand)
open PortChart.Exit.RoundState.Rotor (Cursor)
open WordRelative.Source (Journal Phase)
open WordOrbit (Invoice)
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {c : Cursor sc u}
  {l d m k : Nat}

theorem actual_phase_subledger {ls : List (Invoice F P)} (ph : Phase c ls)
    (hn : 1 ≤ grand u) (hl : 1 ≤ l) (mle : m ≤ grand u*l)
    (kle : k+1 ≤ l) (dle : d ≤ l) (dep : depth (6*grand u) ≤ l) :
    (ls.map (fun v => receipt u sc v d (blockCount (grand u)) (blockWidth (grand u)) m k)).sum ≤
      299060*(grand u*grand u*blockWidth (grand u)*l*l*l) :=
  release_subledger hn hl mle kle dle dep (per_phase ph d _ _ m k)

theorem actual_journal_subledger {phases : List (List (Invoice F P))} {ans : Option (ParityLayout.Pairs Nat)}
    (j : Journal c phases ans)
    (hn : 1 ≤ grand u) (hl : 1 ≤ l) (mle : m ≤ grand u*l)
    (kle : k+1 ≤ l) (dle : d ≤ l) (dep : depth (6*grand u) ≤ l) :
    (phases.map fun ls =>
      (ls.map (fun v => receipt u sc v d (blockCount (grand u)) (blockWidth (grand u)) m k)).sum).sum ≤
      phases.length * (299060*(grand u*grand u*blockWidth (grand u)*l*l*l)) := by
  induction j with
  | endAt now _ =>
    simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,List.length_cons,List.length_nil,Nat.zero_add,Nat.one_mul] using actual_phase_subledger now hn hl mle kle dle dep
  | moreAt now _ _ ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    exact Nat.le_trans (Nat.add_le_add (actual_phase_subledger now hn hl mle kle dle dep) ih)
      (Nat.le_of_eq (Nat.add_comm _ _))

#print axioms actual_journal_subledger
#print axioms release_subledger
#print axioms planned_rate
end WordAudit
