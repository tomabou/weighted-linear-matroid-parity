import PortChartGaugeFilePainted

/-! Reload the high base once, initialize the two permanent header words and derive disjoint mark and mask boundaries from n and the arena base. -/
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

namespace Files
open PortChart.Exit (Books)
open PortChart.Exit.Compact (Alias ledger)
open PortArm (owner slot Directory)
open PortRole (bank)
open PortScanArena (mark)
open PortSignedCap (roleAt)
open PortGauge.Trim.Pack (Stamped Seal)
variable {F₀ D₀ S₁ M₁ C₁ R₁ Q₁ H₀ T₀ : Nat} {v₀ : Books P}
    {a₀ b₀ : Alias} {d₁ : ForestLine.Executable.Desk F P} {f : Nat→Nat}
    {ms : Nat→Option Nat}

variable {past : Nat→Nat}
open PortSignedCap (exclude)

namespace Repair
variable {a' b' t' m' h' n' : Nat} {ptr orig aux : Nat→Nat} {α : Ctrl F P}

def warm := (((((runUp 30 36 1 264 ;;ₚ runUp 32 31 1 15) ;;ₚ runUp 34 36 1 265) ;;ₚ runUp 40 36 1 280) ;;ₚ runUp 45 36 1 298) ;;ₚ runUp 31 31 1 14) ;;ₚ block [.lit 33 0]

structure Begin (x : Ctrl F P) (R V N d : Nat) : Prop where
  tag : x.index 30=R+264*N
  left : x.index 31=mirror V N
  right : x.index 32=auxBase V N
  zero : x.index 33=0
  stop : x.index 34=R+264*N+N
  role : x.index 40=R+280*N
  target : x.index 45=rootCell R N
  base : x.index 44=V
  endAt : x.index 46=V+8*N+4*d

def warmFee (N : Nat) := 1154*N+19
def prime (t : Table) := ((block [.mov 46 26] ;;ₚ locate t) ;;ₚ block [.mov 44 31]) ;;ₚ warm
def primeFee (n : Nat) := (1+vaultFee n)+1+warmFee (physical n)

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem warmRun (sc : Scalars P) (u : Input F P) (dim : x.index 1=N)
    (r : x.index 36=R) (v : x.index 31=V) (back : x.index 44=V)
    (endAt : x.index 46=V+8*N+4*d) :
    ∃y,Runs sc u warm x y (warmFee N) ∧ Untouched x y 10 48 ∧ Begin y R V N d := by
  obtain ⟨y0,p0,e0⟩:=runUpRun sc u x 30 36 1 264 (by decide) (by unfold guard;omega) (by decide) (by decide)
  obtain ⟨y1,p1,e1⟩:=runUpRun sc u y0 32 31 1 15 (by decide) (by unfold guard;omega) (by decide) (by decide)
  obtain ⟨y2,p2,e2⟩:=runUpRun sc u y1 34 36 1 265 (by decide) (by unfold guard;omega) (by decide) (by decide)
  obtain ⟨y3,p3,e3⟩:=runUpRun sc u y2 40 36 1 280 (by decide) (by unfold guard;omega) (by decide) (by decide)
  obtain ⟨y4,p4,e4⟩:=runUpRun sc u y3 45 36 1 298 (by decide) (by unfold guard;omega) (by decide) (by decide)
  obtain ⟨y5,p5,e5⟩:=runUpRun sc u y4 31 31 1 14 (by decide) (by unfold guard;omega) (by decide) (by decide)
  rw [e0.keep 1 (by unfold guard;omega)] at p1 e1
  rw [e1.keep 1 (by unfold guard;omega)] at p2 e2
  rw [e0.keep 1 (by unfold guard;omega)] at p2 e2
  rw [e2.keep 1 (by unfold guard;omega)] at p3 e3
  rw [e1.keep 1 (by unfold guard;omega)] at p3 e3
  rw [e0.keep 1 (by unfold guard;omega)] at p3 e3
  rw [e3.keep 1 (by unfold guard;omega)] at p4 e4
  rw [e2.keep 1 (by unfold guard;omega)] at p4 e4
  rw [e1.keep 1 (by unfold guard;omega)] at p4 e4
  rw [e0.keep 1 (by unfold guard;omega)] at p4 e4
  rw [e4.keep 1 (by unfold guard;omega)] at p5 e5
  rw [e3.keep 1 (by unfold guard;omega)] at p5 e5
  rw [e2.keep 1 (by unfold guard;omega)] at p5 e5
  rw [e1.keep 1 (by unfold guard;omega)] at p5 e5
  rw [e0.keep 1 (by unfold guard;omega)] at p5 e5

  let y:=setI y5 33 0
  have p : Runs sc u (block [.lit 33 0]) y5 y 1:=straight sc u y5 _
  have h:=(((((e0.toSame.trans e1.toSame).trans e2.toSame).trans e3.toSame).trans e4.toSame).trans e5.toSame)
  refine ⟨y,((((((p0.seq p1).seq p2).seq p3).seq p4).seq p5).seq p).mono (by unfold warmFee;rw [dim];omega),
    ⟨?_,h.field,h.val,h.res⟩,⟨?_,?_,?_,rfl,?_,?_,?_,?_,?_⟩⟩
  · intro i l
    unfold y
    rw [set_ne _ _ (by omega),h.keep _ (by unfold guard;omega)]
  · change y5.index 30=_
    rw [e5.kept _ (by decide) (by decide),e4.kept _ (by decide) (by decide),e3.kept _ (by decide) (by decide),e2.kept _ (by decide) (by decide),e1.kept _ (by decide) (by decide),e0.out,r,dim,Nat.mul_comm N 264]
  · change y5.index 31=_
    rw [e5.out,e4.kept _ (by decide) (by decide),e3.kept _ (by decide) (by decide),e2.kept _ (by decide) (by decide),e1.kept _ (by decide) (by decide),e0.kept _ (by decide) (by decide),v,dim,Nat.mul_comm N 14];rfl
  · change y5.index 32=_
    rw [e5.kept _ (by decide) (by decide),e4.kept _ (by decide) (by decide),e3.kept _ (by decide) (by decide),e2.kept _ (by decide) (by decide),e1.out,e0.kept _ (by decide) (by decide),v,dim,Nat.mul_comm N 15];rfl
  · change y5.index 34=_
    rw [e5.kept _ (by decide) (by decide),e4.kept _ (by decide) (by decide),e3.kept _ (by decide) (by decide),e2.out,e1.kept _ (by decide) (by decide),e0.kept _ (by decide) (by decide),r,dim,Nat.mul_comm N 265];omega
  · change y5.index 40=_
    rw [e5.kept _ (by decide) (by decide),e4.kept _ (by decide) (by decide),e3.out,e2.kept _ (by decide) (by decide),e1.kept _ (by decide) (by decide),e0.kept _ (by decide) (by decide),r,dim,Nat.mul_comm N 280]
  · change y5.index 45=_
    rw [e5.kept _ (by decide) (by decide),e4.out,e3.kept _ (by decide) (by decide),e2.kept _ (by decide) (by decide),e1.kept _ (by decide) (by decide),e0.kept _ (by decide) (by decide),r,dim,Nat.mul_comm N 298];rfl
  · change y5.index 44=_
    rw [e5.kept _ (by decide) (by decide),e4.kept _ (by decide) (by decide),e3.kept _ (by decide) (by decide),e2.kept _ (by decide) (by decide),e1.kept _ (by decide) (by decide),e0.kept _ (by decide) (by decide),back]
  · change y5.index 46=_
    rw [e5.kept _ (by decide) (by decide),e4.kept _ (by decide) (by decide),e3.kept _ (by decide) (by decide),e2.kept _ (by decide) (by decide),e1.kept _ (by decide) (by decide),e0.kept _ (by decide) (by decide),endAt]

theorem primeRun (sc : Scalars P) (sp : PortFreshBank.Space t u x)
    (ar : Arena t u R x) (dim : x.index 1=physical u.n) (inner : x.index 5=width u.n)
    (stop : x.index 26=vault u.n R+8*physical u.n+4*d) :
    ∃ y,Runs sc u (prime t) x y (primeFee u.n) ∧ Untouched x y 10 48 ∧
      Begin y R (vault u.n R) (physical u.n) d := by
  let m:=setI x 46 (x.index 26)
  have q : Runs sc u (block [.mov 46 26]) x m 1:=straight sc u x _
  have e : PortRefresh.Resident t u R x m := by
    intro i h
    have :=ceiling t
    exact set_ne _ _ (by omega)
  obtain ⟨a,b⟩:=e.metadata ar sp
  obtain ⟨v,r,g,_,v₀,l⟩:=addressesRun sc b a dim inner
  let z:=setI v 44 (v.index 31)
  have w : Runs sc u (block [.mov 44 31]) v z 1:=straight sc u v _
  have k : z.index 46=vault u.n R+8*physical u.n+4*d := by
    unfold z
    rw [set_ne _ _ (by decide),g.same _ (by decide)]
    exact (show m.index 46=x.index 26 from set_eq _ _ _).trans stop
  obtain ⟨y,p,h,ready⟩:=warmRun sc u (x:=z) ((g.same _ (by decide)).trans dim) l v₀ v₀ k
  refine ⟨y,((q.seq r).seq w).seq p,⟨?_,h.field.trans g.field,h.val.trans g.val,h.res.trans g.res⟩,ready⟩
  intro i s
  rw [h.same _ s]
  unfold z
  rw [set_ne _ _ (by omega),g.same _ (by omega)]
  exact set_ne _ _ (by omega)

#print axioms primeRun

end Repair

end Files
end Yard
end Trim
end PortGauge
