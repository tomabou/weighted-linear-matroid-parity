import PortChartGaugeSum

/-! Complete scalar pre-pass, driven by contiguous raw endpoint prices and the seven-word cut cards. The score bank starts arbitrary and is defined on every physical slot at exit. -/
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

def prime := (block [.lit 17 49] ;;ₚ vector true) ;;ₚ block [.mov 12 21]
def cmd := prime ;;ₚ sum
def payment (N L : Nat) := (1+fee N+1)+total N L
structure Inputs (x : Ctrl F P) (N S D J : Nat) (ks : List Nat) : Prop where
  regs : Entry x N S D (J+7*ks.length)
  start : x.index 21=J
  safe : D+2*N≤S

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P}

theorem primeRun (sc : Scalars P) (u : Input F P) (h : Inputs x N S D J ks) :
    ∃ y,Runs sc u prime x y (1+fee N+1) ∧ Frame x y S N ∧
      Entry y N S J (J+7*ks.length) ∧ Stored y N S (raw x D) (fun _=>0) := by
  let v := setI x 17 49
  have p : Runs sc u (block [.lit 17 49]) x v 1 := straight sc u x _
  have e : Frame x v S N :=
    ⟨fun _ h=>set_ne _ _ (by unfold fixed at h;omega),rfl,rfl,fun _ _=>rfl⟩
  have init : Supply true (fun _=>true) D S 49 N v := by
    refine ⟨Nat.le_refl _,h.regs.n,h.regs.zero,?_,fun _ _ _=>rfl,fun h=>False.elim (Bool.false_ne_true h.symm)⟩
    intro i hi
    have lo := h.safe
    simp [source,stride];omega
  obtain ⟨m,q,b⟩ := vectorRun sc u init h.regs.start h.regs.cache (set_eq _ _ _)
  have into := e.trans b.frame
  have start := (into.ix 21 (by unfold fixed;decide)).trans h.start
  let y := setI m 12 J
  have t : Runs sc u (block [.mov 12 21]) m y 1 := by
    rw [show y=setI m 12 (m.index 21) by rw [start]]
    exact straight sc u m _
  have g : Frame m y S N :=
    ⟨fun _ h=>set_ne _ _ (by unfold fixed at h;omega),rfl,rfl,fun _ _=>rfl⟩
  have full := into.trans g
  exact ⟨y,(p.seq q).seq t,full,full.entry h.regs (set_eq _ _ _),b.first.same rfl⟩

theorem run (sc : Scalars P) (u : Input F P) (h : Inputs x N S D J ks)
    (raws : Ledger x N S w J ks) (order : ks.Perm w.cs) :
    ∃ y,Runs sc u cmd x y (payment N ks.length) ∧ Frame x y S N ∧
      Stored y N S (raw x D) (Exit.Reopen.Gauge.Spine.depths w) := by
  obtain ⟨m,p,f,k,base⟩ := primeRun sc u h
  obtain ⟨y,q,g,c⟩ := sumRun sc u k (f.ledger raws) base
  have eq : (fun i=>0+depth w.sets w.q ks i)=Exit.Reopen.Gauge.Spine.depths w := by
    funext i;rw [sameDepth w order,Exit.Reopen.Gauge.Spine.depths];grind only
  rw [eq] at c
  exact ⟨y,p.seq q,f.trans g,c⟩

theorem linear (pos : 0<N) (few : L≤N) : payment N L ≤ 80*N*N := by
  have l := Nat.mul_le_mul_right (amount N+2) few
  have h : N≤N*N := Nat.le_mul_of_pos_right _ pos
  unfold payment total amount fee at *
  simp only [Nat.mul_add,Nat.mul_assoc] at *
  rw [←Nat.mul_assoc N N 25] at l
  omega

#print axioms run
#print axioms linear
end Cache
end PortGauge

