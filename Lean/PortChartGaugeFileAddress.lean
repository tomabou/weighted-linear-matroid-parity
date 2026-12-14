import PortChartGaugeFileRead

/-! Binding physical owner and role handles once per compacted cut. Subsequent clock passes re-use these addresses instead of replaying unary label arithmetic. -/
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

variable {o : Nat}
def aim := (runUp 30 29 20 2 ;;ₚ runUp 31 27 20 1) ;;ₚ runUp 32 27 21 1
def indexItem := load ;;ₚ aim

structure Named (x : Ctrl F P) (A T U : Nat) (w : Books P) (k o : Nat) : Prop
    extends Seen x A w k o where
  vertex : x.index 30=slot T (w.link k).1
  role₁ : x.index 31=U+(w.link k).1
  role₂ : x.index 32=U+(w.link k).2

structure Stable (x y : Ctrl F P) : Prop where
  keep : ∀i,i≤10 ∨ 22≤i ∧ i≤29 ∨ 32<i → y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result


variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}


theorem aimRun (sc : Scalars P) (u : Input F P)
    (v : Seen x A v₀ k o) (tag : x.index 29=T) (fee : x.index 27=U)
    (l : (v₀.link k).1<N) (r : (v₀.link k).2<N) :
    ∃y,Runs sc u aim x y (13*N+9) ∧ Untouched x y 11 32 ∧ Named y A T U v₀ k o ∧
      (∀i,i≠11 → i<30 ∨ 32<i → y.index i=x.index i) := by
  obtain ⟨m,p,a⟩:=runUpRun sc u x 30 29 20 2 (by decide) (by unfold guard;decide)
    (by decide) (by decide)
  obtain ⟨b,q,g⟩:=runUpRun sc u m 31 27 20 1 (by decide) (by unfold guard;decide)
    (by decide) (by decide)
  obtain ⟨y,t,h⟩:=runUpRun sc u b 32 27 21 1 (by decide) (by unfold guard;decide)
    (by decide) (by decide)
  have keep (i : Nat) (e : i≠11) (d : i<30 ∨ 32<i) : y.index i=x.index i :=
    (h.kept _ e (by omega)).trans ((g.kept _ e (by omega)).trans (a.kept _ e (by omega)))
  have fs (i : Nat) (hi : i<30) (f : i≠11) : b.index i=x.index i :=
    (g.kept _ f (by omega)).trans (a.kept _ f (by omega))
  rw [fs _ (by decide) (by decide),v.right] at t
  rw [a.kept _ (by decide) (by decide),v.left] at q
  rw [v.left] at p
  refine ⟨y,((p.seq q).seq t).mono (by omega),
    ⟨fun _ e=>keep _ (by omega) (by omega),h.field.trans (g.field.trans a.field),
    h.val.trans (g.val.trans a.val),h.res.trans (g.res.trans a.res)⟩,
    ⟨v.keep (fun _ _ _=>keep _ (by omega) (by omega)),?_,?_,?_⟩,keep⟩
  · rw [h.kept _ (by decide) (by decide),g.kept _ (by decide) (by decide),a.out,tag,v.left,
      slot,Nat.mul_comm _ 2]
  · rw [h.kept _ (by decide) (by decide),g.out,Nat.mul_one,
      a.kept _ (by decide) (by decide),a.kept _ (by decide) (by decide),fee,v.left]
  rw [h.out,Nat.mul_one,fs _ (by decide) (by decide),fs _ (by decide) (by decide),fee,v.right]

theorem indexRun (sc : Scalars P) (u : Input F P)
    (p : Control x N J D E S M F₀ T U) (h : SealAt x N J D A v₀ k o) (lo : 49≤J) (high : 49≤D)
    (l : (v₀.link k).1<N) (r : (v₀.link k).2<N) :
    ∃y,Runs sc u indexItem x y (13*N+27) ∧ Stable x y ∧ Named y A T U v₀ k o := by
  obtain ⟨z,q,f,seen⟩:=loadRun sc u p h lo high
  obtain ⟨y,t,g,now,keep⟩:=aimRun sc u seen ((f.same _ (by decide)).trans p.mark)
    ((f.same _ (by decide)).trans p.role) l r
  exact ⟨y,(q.seq t).mono (by omega),⟨fun _ e=>(keep _ (by omega) (by omega)).trans
    (f.same _ (by omega)),g.field.trans f.field,g.val.trans f.val,g.res.trans f.res⟩,now⟩

#print axioms indexRun

end Files
end Yard
end Trim
end PortGauge
