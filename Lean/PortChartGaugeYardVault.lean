import PortChartGaugeYardFeed

/-! Physical pointers to the dense high-vault and retained-route stripes. Addressing uses only bounded unary loops within the same charged pass. -/
namespace PortGauge
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags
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

set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
namespace Trim
variable {F P : Type} {u : Input F P} {t : Table} {d r : Nat} {x y z : Ctrl F P}
    {i j k n p : Nat} {ys : List Nat} {H : Nat→Bool} {rev : Bool} {s s₂ : Store F}
    {l : Nat} {a : Recipe .rect (2*l) (4*l+1)}

open PortChart.Replay (Untouched hop jumped hopRun)
open Seek (Query Ready Bank Cells)
variable {K A B J M N R E W : Nat} {q : Query P}


variable {S D L V U X T C : Nat} {rs cs xs : List Nat}

variable {rmap cmap : Nat→Nat} {dest : Nat} {mat : Nat→Nat→F}


open Deck (Gap key)
open Form (Raw Patch)
open Reroll (Item control Same routed)
variable {Z Y : Nat} {fs : Nat→Nat→Bool} {ks : List Nat}

open ForestLine.Executable (Proposal)
open PortChart.Exit (Harvest Annotated rack reserve)
open PortBatchArchive (Banks)
open PortChart.Exit.Reopen (tip)
open PortChart.Exit.Reopen.Gauge (row)
open PortChart.Exit.Reopen.Gauge.Device (rotate)
open StencilPivotQueue (Pairs)
open StencilClipSpec (agrees)
open ParityPriceDigits (count)
open ParityPrice (Lex)
open ParityPeelPass (Gate)
variable {h : Harvest F P} {S₀ : Labels} {B₀ N₀ : List Nat}
   {v : PortPrefix.Book F P} {r₀ : PortRoster.Roster} {xs₀ : Pairs} {d₀ : PortPivot.Bid}
   {resume : Nat} {w : Ctrl F P} {p₀ : Region} {b : Proposal F (Lex P)}

namespace Yard
open PortScanSort (levels)
open PortScanArena (Arena limit)
open PortFreshBank (top)
variable {R₀ Q : Nat}

open PortScanGrow (Gain Performs times timesRun)

def reach := times 13 (times 12 (hop 2 5 880))
def reachFee (N w : Nat) := N*(N*((w*(880+3)+2)+3)+2+3)+2
def slide := times 12 (hop 2 1 3)
def slideFee (N : Nat) := N*(N*6+2+3)+2
def locate (t : Table) := (((setup t ;;ₚ reach) ;;ₚ block [.mov 31 2]) ;;ₚ slide) ;;ₚ
  block [.mov 30 2,.mov 2 37]
def vaultFee (n : Nat) := 1300*(physical n*(physical n*width n))

theorem vaultBound (hn : 0<n) :
    PortScanMeta.fee (physical n)+3+reachFee (physical n) (width n)+1+
      slideFee (physical n)+2≤vaultFee n := by
  have big:=growth hn
  have w:=FiveBound.width_pos hn
  have run:=Nat.mul_le_mul_left (physical n)
    (Nat.mul_le_mul_left (physical n) (show width n*(880+3)+2+3≤width n*(896+3)+2+3 by omega))
  have g:=Nat.mul_le_mul_left (physical n) (Nat.le_mul_of_pos_right (physical n) w)
  have h:=facts hn
  unfold price growFee at big
  unfold reachFee slideFee vaultFee
  simp only [Nat.mul_add] at run big ⊢
  rw [←Nat.mul_assoc (physical n) (physical n) 6,Nat.mul_comm (_*_) 6]
  omega


variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}


theorem reachRun (sc : Scalars P) (u : Input F P) (N w : Nat) :
    Performs sc u N w 14 (N*(N*(w*880))) (reachFee N w) reach := by
  apply timesRun (by decide : 11≤13)
  apply timesRun (by decide : 11≤12)
  intro x _ inner
  have p:=hopRun sc u x 2 5 880 (by decide) (by decide) (by decide)
  rw [inner] at p
  refine ⟨_,p,?_,?_,rfl,rfl,rfl⟩
  · rw [jumped,set_ne _ _ (by decide),set_eq]
  intro i hi low
  rw [jumped,set_ne _ _ (by omega),set_ne _ _ hi]

theorem slideRun (sc : Scalars P) (u : Input F P) (N w : Nat) :
    Performs sc u N w 13 (N*(N*3)) (slideFee N) slide := by
  apply timesRun (by decide : 11≤12)
  intro x dim _
  have p:=hopRun sc u x 2 1 3 (by decide) (by decide) (by decide)
  rw [dim] at p
  refine ⟨_,p,?_,?_,rfl,rfl,rfl⟩
  · rw [jumped,set_ne _ _ (by decide),set_eq]
  intro i hi low
  rw [jumped,set_ne _ _ (by omega),set_ne _ _ hi]

theorem locateRun (sc : Scalars P) (sp : PortFreshBank.Space t u x)
    (a : Arena t u R x) (dim : x.index 1=physical u.n) (inner : x.index 5=width u.n) :
    ∃y,Runs sc u (locate t) x y (vaultFee u.n) ∧ Untouched x y 10 39 ∧
      y.index 30=vault u.n R+3*(physical u.n*physical u.n) ∧ y.index 31=vault u.n R := by
  have pos : 0<u.n:=Nat.lt_of_lt_of_le sp.legal.1 sp.legal.2
  obtain ⟨v,r,g,f,k⟩:=PortRole.recoverRun sc sp
  let m:=setI (setI v 37 (v.index 2)) 2 (v.index 36)
  have p : Runs sc u (block [.mov 37 2,.mov 2 36]) v m 2:=straight sc u v _
  have atM (i : Nat) (h : i≠2) (l : i<10 ∨ 39<i) : m.index i=x.index i := by
    unfold m
    rw [set_ne _ _ h,set_ne _ _ (by omega)]
    exact g.same i (by omega)
  obtain ⟨z,b,d⟩:=reachRun sc u (physical u.n) (width u.n) m
    ((atM _ (by decide) (by omega)).trans dim) ((atM _ (by decide) (by omega)).trans inner)
  have high : z.index 2=vault u.n R := by
    rw [d.total]
    unfold m vault
    rw [set_eq,f,a.first,Nat.mul_comm (width u.n) 880,Nat.mul_left_comm (physical u.n) 880,
      Nat.mul_left_comm (physical u.n) 880]
  let q:=setI z 31 (z.index 2)
  have h : Runs sc u (block [.mov 31 2]) z q 1:=straight sc u z _
  obtain ⟨w,c,e⟩:=slideRun sc u (physical u.n) (z.index 5) q
    ((d.fixed 1 (by decide) (by decide)).trans ((atM _ (by decide) (by omega)).trans dim)) rfl
  let y:=setI (setI w 30 (w.index 2)) 2 (w.index 37)
  have done : Runs sc u (block [.mov 30 2,.mov 2 37]) w y 2:=straight sc u w _
  refine ⟨y,((((r.seq p).seq b).seq h).seq c |>.seq done).mono (vaultBound pos),
    ⟨?_,e.field.trans (d.field.trans g.field),e.val.trans (d.val.trans g.val),
      e.res.trans (d.res.trans g.res)⟩,?_,?_⟩
  · intro i hi
    unfold y
    by_cases t : i=2
    · rw [t,set_eq,e.fixed _ (by decide) (by decide)]
      unfold q
      rw [set_ne _ _ (by decide),d.fixed _ (by decide) (by decide)]
      unfold m
      rw [set_ne _ _ (by decide),set_eq,g.same _ (by decide)]
    rw [set_ne _ _ t,set_ne _ _ (by omega),e.fixed _ t (by omega)]
    unfold q
    rw [set_ne _ _ (by omega),d.fixed _ t (by omega)]
    exact atM _ t hi
  · unfold y
    rw [set_ne _ _ (by decide),set_eq,e.total]
    change z.index 2+_=_
    rw [high,←Nat.mul_assoc,Nat.mul_comm (_*_) 3]
  unfold y
  rw [set_ne _ _ (by decide),set_ne _ _ (by decide),e.fixed _ (by decide) (by decide)]
  exact high

#print axioms locateRun

end Yard
end Trim
end PortGauge
