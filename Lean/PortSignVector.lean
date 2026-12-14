import PortSignDifference
/-! One complete card action on a contiguous vector.  The indirect lookup
reads a copied mask, so there is no index-addition primitive or per-axis hop. -/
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

def roll := block [.inc 27,.inc 28,.inc 29,.inc 30,.inc 30]
def computeAt := adjust ;;ₚ roll
def start := block [.lit 27 0,.mov 28 23,.mov 29 40,.mov 30 41,.mov 36 35,.inc 36]
def lane := start ;;ₚ loop (.le 1 27) computeAt
def cut (g : Nat→Nat) (s : Nat→Bool) (w : Lex P) (i : Nat) : Lex P :=
  if s i=s (g i) then 0 else w

structure SoFar (x y : Ctrl F P) (T D N i : Nat) (g : Nat→Nat)
    (s : Nat→Bool) (w : Lex P) : Prop where
  edit : Delta x y T T D (D+2*i)
  count : y.index 27=i
  bits : y.index 28=T+i
  refs : y.index 29=T+N+i
  out : y.index 30=D+2*i
  low : y.index 35=x.index 35
  high : y.index 36=x.index 35+1
  prev : ∀k<i,raw y D k=raw x D k-cut g s w k

theorem laneRun (sc : Scalars P) (u : Input F P) (tune : Tuned x N T D U)
    (cur : x.index 35=q) (lo : q+2≤D)
    (bits : ∀i<N,x.index (T+i)=(s i).toNat)
    (links : Links x N T g) (bd : Bounded N g) :
    ∃y,Runs sc u lane x y (6+(N*17+1)) ∧ Delta x y T T D (D+2*N) ∧
      y.index 35=q ∧ ∀i<N,raw y D i=raw x D i-cut g s (value x q) i := by
  let ls : List Atom := [.lit 27 0,.mov 28 23,.mov 29 40,.mov 30 41,.mov 36 35,.inc 36]
  let v := after sc x ls
  have run : Runs sc u start x v 6 := straight sc u x ls
  let I (i : Nat) (y : Ctrl F P) := SoFar x y T D N i g s (value x q)
  have init : I 0 v := by
    refine ⟨⟨?_,fun _ _=>rfl,rfl,rfl⟩,rfl,tune.i₀,tune.i₁,tune.out,rfl,rfl,
      fun _ h=>False.elim (by omega)⟩
    intro j h _;simp only [v,ls,after,act];repeat rw [set_ne _ _ (by omega)]
  have low := tune.low
  have go (i : Nat) (hi : i<N) (y : Ctrl F P) (m : I i y) :
      ¬test y (.le 1 27) ∧ ∃z,Runs sc u computeAt y z 15 ∧ I (i+1) z := by
    have size := (m.edit.ix 1 (by omega) (by omega)).trans tune.n
    have jq := m.low.trans cur
    have jq' : y.index 36=q+1 := by rw [m.high,cur]
    have present (j : Nat) (hj : j<N) : y.index (T+j)=(s j).toNat :=
      (m.edit.ix _ (by omega) (by omega)).trans (bits _ hj)
    have ref : y.index (T+N+i)=T+g i :=
      (m.edit.ix _ (by omega) (by omega)).trans (links i hi)
    obtain ⟨z,r,h⟩ := adjustRun sc u m.out jq jq' (by omega) low m.bits m.refs ref
      (present i hi) (present _ (bd i hi))
    let b := after sc z [.inc 27,.inc 28,.inc 29,.inc 30,.inc 30]
    have t : Runs sc u roll z b 5 := straight sc u z _
    have next : Delta y b T T (D+2*i) (D+2*i+2) := by
      refine ⟨?_,h.val,h.field,h.res⟩
      intro j a _
      simp only [b,after,act];repeat rw [set_ne _ _ (by omega)]
      exact h.keep j (by omega)
    have carry : Delta x b T T D (D+2*(i+1)) := by
      rw [Nat.mul_succ]
      exact m.edit.append next (by omega) (by omega) (by omega) (by omega)
    refine ⟨by rw [test,size,m.count];omega,b,r.seq t,carry,?_,?_,?_,?_,?_,?_,?_⟩
    · exact congrArg (·+1) ((h.keep _ (by decide)).trans m.count)
    · change z.index 28+1=_;rw [h.keep 28 (by decide),m.bits];omega
    · change z.index 29+1=_;rw [h.keep 29 (by decide),m.refs];omega
    · change z.index 30+1+1=_;rw [h.keep 30 (by decide),m.out];omega
    · exact (h.keep 35 (by decide)).trans m.low
    · exact (h.keep 36 (by decide)).trans m.high
    intro k hk
    by_cases e : k=i
    · subst k
      change value z (D+2*i)=value x (D+2*i)-_
      rw [h.eq,m.edit.key (j:=D+2*i) (by omega),m.edit.key (j:=q) (by omega)]
      rfl
    rw [next.price (by omega),m.prev _ (by omega)]
  have done (y : Ctrl F P) (m : I N y) : test y (.le 1 27) := by
    rw [test,m.edit.ix 1 (by omega) (by omega),tune.n,m.count];exact Nat.le_refl _
  obtain ⟨y,c,h⟩ := iterate I init go done
  exact ⟨y,run.seq c,h.edit,h.low.trans cur,h.prev⟩

#print axioms laneRun

end PortSignInstall
