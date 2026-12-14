import PortFreshInit

/-! A fixed, linear RAM program constructs the free-pair stream from
the live roster, in increasing order and clipped to the phase cap. -/
namespace PortFreshBank
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortRoster (Layout Encoded Roster Shows)
open PortChart.Replay (Untouched hop jumped hopRun)
open PortPivot (Bid)
open PortBill (physical lines)
open PortFreshPairs (quota queue clear)
open ParityPriceDigits (count)
open StencilPort (header)
open TensorBlocks (Table)

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable {F P : Type} {u : Input F P} {t : Table} {d : Bid} {x y z : Ctrl F P}
    {i j p n : Nat} {R C xs : List Nat} {r : Roster}

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]


theorem bodyRun (sc : Scalars P) (all : Shows (physical u.n) r false R C)
    (enc : Encoded t u r x) (v : Place t u x i (scan (cap u) i (R++C)))
    (hi : i<physical u.n/2) :
    ∃ y, Runs sc u body x y 16 ∧ Frame t u x y ∧
      Place t u y (i+1) (scan (cap u) (i+1) (R++C)) := by
  obtain ⟨a,p,f,m,n⟩ := fetchRun sc v
  have ok : clear (R++C) i=true ↔ a.index 17=0 ∧ a.index 18=0 := by
    rw [m,n,idle all enc (i:=2*i) (by omega),idle all enc (i:=2*i+1) (by omega),
      clear,decide_eq_true_eq]
  obtain ⟨b,q,g,k⟩ := decideRun sc (v.quiet f) _ ok
  obtain ⟨c,w,j,l⟩ := walkRun sc k
  rw [snoc]
  exact ⟨_,p.seq (q.seq w),((Frame.scratch _ _ (by decide) (by decide) f).trans g).trans j,l⟩

def program (t : Table) := prep t ;;ₚ loop (.le (header t) 13) body

theorem run (sc : Scalars P) (lay : Space t u x)
    (all : Shows (physical u.n) r false R C) (enc : Encoded t u r x) :
    ∃ y, Runs sc u (program t) x y (70*physical u.n+37) ∧ Frame t u x y ∧
      Stored t u y (queue (physical u.n) (lines u.m u.n) (R++C)) := by
  obtain ⟨a,p,f,v⟩ := prepRun sc lay
  let I := fun i y=>Frame t u x y ∧ Place t u y i (scan (cap u) i (R++C))
  have start : I 0 a := by
    refine ⟨f,?_⟩
    simpa only [scan,List.range_zero,List.filter_nil,List.take_nil] using v
  have step (i : Nat) (h : i<physical u.n/2) (y : Ctrl F P) (k : I i y) :
      ¬test y (.le (header t) 13) ∧ ∃ z, Runs sc u body y z 16 ∧ I (i+1) z := by
    obtain ⟨z,b,g,l⟩ := bodyRun sc all (k.1.encoded enc) k.2 h
    exact ⟨by rw [test,k.2.dim,k.2.raw];omega,z,b,k.1.trans g,l⟩
  have stop (y : Ctrl F P) (k : I (physical u.n/2) y) : test y (.le (header t) 13) := by
    rw [test,k.2.dim,k.2.raw];unfold physical;omega
  obtain ⟨y,q,d⟩ := iterate I start step stop
  refine ⟨y,(p.seq q).mono (by omega),d.1,?_,?_,?_⟩
  · rw [d.2.ptr];omega
  · rw [d.2.ptr,top]
    exact Nat.add_le_add_left (List.length_take_le _ _) _
  rw [d.2.ptr]
  exact d.2.cells

#print axioms bodyRun
#print axioms run
end PortFreshBank
