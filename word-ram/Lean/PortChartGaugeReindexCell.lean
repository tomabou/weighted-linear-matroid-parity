import PortChartGaugeReroll

/-! The canonicalization kernel reads one buffered cell by its two routed coordinates, or emits zero without an out-of-domain read for a sentinel. Exactly one fresh field word is written. -/
namespace PortGauge
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun)
open PortPivot (Bid)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live Returned)

open StencilGaugeLane (flags)
open StencilClipLane (Bits)
open StencilPivotBuild (probe firstFee)
open PortChart.PriceBank (At ptrs read)
open StencilPivotWindow (ceiling bounds)
open StencilShearScalar (Preserve Saved)
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
namespace Reroll
variable {F P : Type} {u : Input F P} {t : Table} {d r : Nat} {x y z : Ctrl F P}
    {i j k n p : Nat} {ys : List Nat} {H : Nat→Bool} {rev : Bool} {s s₂ : Store F}
    {l : Nat} {a : Recipe .rect (2*l) (4*l+1)}

open PortChart.Replay (Untouched hop jumped hopRun)
open Seek (Query Ready Bank Cells)
variable {K A B J M N R E W : Nat} {q : Query P}

open Deck (Addresses Geometry)
open Cache (upper lower)
variable {S D L V U X T C : Nat} {rs cs xs : List Nat}

variable {rmap cmap : Nat→Nat} {dest : Nat} {mat : Nat→Nat→F}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P}

def erase := one (.minus (.ptr 26) (.reg 0) (.reg 0))
def publish := one (.minus (.reg 0) (.reg 0) (.reg 0)) ;;ₚ one (.plus (.ptr 26) (.reg 0) (.reg 1))
def relay (t : Table) := lift (probe t) ;;ₚ publish
def output (t : Table) := fork (.le 1 22) erase (fork (.le 1 23) erase (relay t))

structure Output (x y : Ctrl F P) (f : F) : Prop where
  keep : ∀ i,Saved i → y.index i=x.index i
  data : y.field (x.index 26)=f
  outside : ∀ i,3≤i → i≠x.index 26 → y.field i=x.field i
  value : y.value=x.value
  result : y.result=x.result

theorem eraseRun (sc : Scalars P) (u : Input F P) (x : Ctrl F P) :
    ∃ y,Runs sc u erase x y 1 ∧ Output x y 0 := by
  let y := setF x (x.index 26) (x.field 0-x.field 0)
  have e : Runs sc u erase x y 1 := by apply Runs.op;intro;rfl
  exact ⟨y,e,fun _ _=>rfl,by simp [y,setF,put];grind only,fun i _ h=>by simp [y,setF,put,h],rfl,rfl⟩

theorem publishRun (sc : Scalars P) (u : Input F P) (x : Ctrl F P) :
    ∃ y,Runs sc u publish x y 2 ∧ Output x y (x.field 1) := by
  let m := setF x 0 (x.field 0-x.field 0)
  let y := setF m (m.index 26) (m.field 0+m.field 1)
  have e : Runs sc u (one (.minus (.reg 0) (.reg 0) (.reg 0))) x m 1 := by apply Runs.op;intro;rfl
  have f : Runs sc u (one (.plus (.ptr 26) (.reg 0) (.reg 1))) m y 1 := by apply Runs.op;intro;rfl
  exact ⟨y,e.seq f,fun _ _=>rfl,by simp [y,m,setF,put];grind only,
    fun i l h=>by simp [y,m,setF,put,h,show i≠0 by omega],rfl,rfl⟩

theorem relayRun (sc : Scalars P) (b : Live t u s x)
    (u₁ : x.index 22<physical u.n) (v₁ : x.index 23<physical u.n) :
    ∃ y,Runs sc u (relay t) x y (firstFee t (width u.n)+2) ∧
      Output x y (eval s (x.index 22) (x.index 23)) := by
  obtain ⟨z,e,g,o,d⟩ := StencilShearScalar.read false b (PortDispatch.capacity u.n)
    (k:=22) (by decide) rfl rfl u₁ v₁
  let m := pack x z x.pc
  have q : Runs sc u (lift (probe t)) x m (firstFee t (width u.n)) := liftRun sc u e
  have f : m.index 26=x.index 26 := g.fixed _ (by unfold Saved;decide)
  obtain ⟨y,r,h⟩ := publishRun sc u m
  refine ⟨y,q.seq r,fun _ j=>(h.keep _ j).trans (g.fixed _ j),?_,?_,h.value,h.result⟩
  · rw [←f,h.data];exact o
  intro i lo ne
  rw [h.outside _ lo (by rw [f];exact ne)]
  exact d _ lo

theorem outputRun (sc : Scalars P) (b : Live t u s x) :
    ∃ y,Runs sc u (output t) x y (firstFee t (width u.n)+6) ∧
      Output x y (cell s (physical u.n) (x.index 22) (x.index 23)) := by
  have size : x.index 1=physical u.n := b.live.factors.dim
  by_cases i : x.index 22<physical u.n
  · have row : ¬test x (.le 1 22) := by rw [test,size];omega
    by_cases j : x.index 23<physical u.n
    · have col : ¬test x (.le 1 23) := by rw [test,size];omega
      obtain ⟨y,p,h⟩ := relayRun sc b i j
      rw [cell,ite_eq_left ⟨i,j⟩]
      exact ⟨y,Runs.no row (Runs.no col p erase) erase,h⟩
    have col : test x (.le 1 23) := by rw [test,size];omega
    obtain ⟨y,p,h⟩ := eraseRun sc u x
    rw [cell,ite_eq_right (by omega)]
    exact ⟨y,(Runs.no row (Runs.yes col p (relay t)) erase).mono (by omega),h⟩
  have row : test x (.le 1 22) := by rw [test,size];omega
  obtain ⟨y,p,h⟩ := eraseRun sc u x
  rw [cell,ite_eq_right (by omega)]
  exact ⟨y,(Runs.yes row p (fork (.le 1 23) erase (relay t))).mono (by omega),h⟩

#print axioms outputRun
end Reroll
end PortGauge

