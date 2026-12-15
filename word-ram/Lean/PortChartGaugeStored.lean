import PortChartGaugeVector

/-! Real signed prices and raw cut charges determine the whole cache; no precomputed eligibility, donor or offset-depth is supplied. -/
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
namespace Cache
variable {F P : Type} {u : Input F P} {t : Table} {d r : Nat} {x y z : Ctrl F P}
    {i j k n p : Nat} {ys : List Nat} {H : Nat→Bool} {rev : Bool} {s s₂ : Store F}
    {l : Nat} {a : Recipe .rect (2*l) (4*l+1)}

open PortChart.Replay (Untouched hop jumped hopRun)
open Seek (Query Ready Bank Cells)
variable {K A B J M N R E W : Nat} {q : Query P}

open Deck (value)
open ParityPrice (Lex)
variable {S D L : Nat} {init on : Bool}
open PortChart.Exit (Books)
open ParityShieldPort (depth)
variable {w : Books P} {ks : List Nat} {m g h₀ : Nat→Lex P}

def raw (x : Ctrl F P) (D : Nat) (i : Nat) := value x (D+2*i)

structure Entry (x : Ctrl F P) (N S D E : Nat) : Prop where
  n : x.index 1=N
  start : x.index 12=D
  cache : x.index 16=S
  last : x.index 18=E
  zero : x.index 20=0

theorem Frame.entry (f : Frame x y S N) (a : Entry x N S D E)
    (e : y.index 12=J) : Entry y N S J E :=
  ⟨(f.ix _ (by unfold fixed;decide)).trans a.n,e,(f.ix _ (by unfold fixed;decide)).trans a.cache,
    (f.ix _ (by unfold fixed;decide)).trans a.last,(f.ix _ (by unfold fixed;decide)).trans a.zero⟩

variable [IntModule P]
structure Stored (x : Ctrl F P) (N S : Nat) (g m : Nat→Lex P) : Prop where
  target : ∀i<N,value x (upper S i)=g i+m i
  score : ∀i<N,value x (lower S i)=m i-g i

structure Raw (x : Ctrl F P) (N S J : Nat) (w : Books P) (k : Nat) : Prop where
  low : 49≤J
  top : J+2≤S
  pay : value x J=w.q k
  addr : 49≤x.index (J+3)
  data : ∀i<N,x.index (x.index (J+3)+i)=(w.sets k i).toNat

def Ledger (x : Ctrl F P) (N S : Nat) (w : Books P) : Nat→List Nat→Prop
  | _,[] => True
  | J,k::ks => Raw x N S J w k ∧ Ledger x N S w (J+7) ks

omit [IntModule P] in
theorem Frame.move (f : Frame x y S N) (r : Raw x N S J w k) : Raw y N S J w k := by
  have l := r.low
  have h := f.ix (J+3) (by unfold fixed;omega)
  refine ⟨l,r.top,(f.before r.top).trans r.pay,by rw [h];exact r.addr,?_⟩
  intro i hi
  have g := r.addr
  rw [h,f.ix _ (by unfold fixed;omega)]
  exact r.data _ hi

omit [IntModule P] in
theorem Frame.ledger (f : Frame x y S N) (r : Ledger x N S w J ks) :
    Ledger y N S w J ks := by
  induction ks generalizing J with
  | nil => trivial
  | cons k ks ih => exact ⟨f.move r.1,ih r.2⟩

theorem Slice.first (p : Slice true H D S R x y N) :
    Stored y N S (raw x D) (fun _=>0) := by
  constructor
  · intro i hi
    have a := (p.data i hi).plus
    simp only [applyTo,source,stride,↓reduceIte,Nat.mul_comm i] at a
    rw [a,raw];grind only
  intro i hi
  have a := (p.data i hi).minus
  simp only [applyTo,source,stride,↓reduceIte,Bool.false_eq_true,Nat.mul_comm i] at a
  rw [a,raw];grind only

def bump (w : Books P) (k : Nat) (m : Nat→Lex P) (i : Nat) :=
  m i+(if w.sets k i then w.q k else 0)

theorem Slice.bumped (p : Slice false (w.sets k) J S R x y N)
    (pay : value x J=w.q k) (old : Stored x N S g m) :
    Stored y N S g (bump w k m) := by
  constructor
  · intro i hi
    rw [(p.data i hi).plus,old.target i hi,bump]
    simp only [applyTo,source,stride,Nat.mul_zero,Nat.add_zero,pay,Bool.false_eq_true,↓reduceIte]
    split <;> grind only
  intro i hi
  rw [(p.data i hi).minus,old.score i hi,bump]
  simp only [applyTo,source,stride,Nat.mul_zero,Nat.add_zero,pay,Bool.false_eq_true,↓reduceIte]
  split <;> grind only

#print axioms Slice.first
#print axioms Slice.bumped
end Cache
end PortGauge

