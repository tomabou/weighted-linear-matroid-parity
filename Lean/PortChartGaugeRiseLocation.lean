import PortChartGaugeRiseCode

/-! Recover the upper slot N−1−k from a physical even axis 2k using only increments and decrements. -/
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

open PortRefresh (Plan)
open PortArm.Donor (Tagged)
open ForestLine.Executable (Desk)
open PortSeat (Locator freshMask table)
variable {rr : PortRoster.Roster} {v₁ : Books P} {ms₁ : Nat→Option Nat}
namespace Rise
variable {m r' b k₁ v₁' prim raw p₁ t₀ : Nat} {x₀ : Ctrl F P}

open PortSeat (ownerIndex)
def rise := block [.inc 16,.inc 16,.dec 23]
def dualCount := loop (.le 18 16) rise
def location := (((block [.lit 16 0,.mov 23 1,.dec 23] ;;ₚ dualCount) ;;ₚ
  runUp 38 30 23 8) ;;ₚ block [.mov 23 38])
def locationFee (N : Nat) := 16*N+8

structure Shape (x y : Ctrl F P) : Prop where
  keep : ∀i,i≠11→i≠16→i≠23→i≠38→y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result


variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem countRun (sc : Scalars P) (u : Input F P)
    (dim : x.index 18=x.index 16+2*k) :
    ∃y,Runs sc u dualCount x y (5*k+1) ∧
      Shape x y ∧ y.index 23=x.index 23-k := by
  induction k generalizing x with
  | zero=>
    have h : test x (.le 18 16):=by rw [test,dim];omega
    exact ⟨x,Runs.stop sc u h _,⟨fun _ _ _ _ _=>rfl,rfl,rfl,rfl⟩,rfl⟩
  | succ k ih=>
    have h : ¬test x (.le 18 16):=by rw [test,dim];omega
    let m:=after sc x [.inc 16,.inc 16,.dec 23]
    have p : Runs sc u rise x m 3:=straight sc u x _
    have next : m.index 18=m.index 16+2*k := by
      change x.index 18=x.index 16+1+1+2*k
      omega
    obtain ⟨y,q,f,z⟩:=ih next
    refine ⟨y,(Runs.again h p q).mono (by omega),⟨?_,f.field,f.val,f.res⟩,?_⟩
    · intro i a b c d
      rw [f.keep _ a b c d]
      simp only [m,after,act]
      repeat rw [set_ne _ _ (by omega)]
    rw [z]
    change x.index 23-1-k=_
    omega

theorem locationRun (sc : Scalars P) (u : Input F P) (dim : x.index 1=N)
    (b : x.index 30=V) (tip : x.index 18=2*k) :
    ∃y,Runs sc u location x y (locationFee N+5*k) ∧ Shape x y ∧
      y.index 23=slots V (ownerIndex N k) := by
  let v:=after sc x [.lit 16 0,.mov 23 1,.dec 23]
  have go : Runs sc u (block [.lit 16 0,.mov 23 1,.dec 23]) x v 3:=straight sc u x _
  obtain ⟨m,q,g,atend⟩:=countRun sc u (x:=v) (k:=k) (by change x.index 18=0+2*k;omega)
  obtain ⟨a,p,f⟩:=runUpRun sc u m 38 30 23 8 (by decide) (by unfold guard;decide)
    (by decide) (by decide)
  have num : m.index 23=N-1-k :=by rw [atend];change x.index 1-1-k=_;rw [dim]
  have first : m.index 30=V:=(g.keep _ (by decide) (by decide) (by decide) (by decide)).trans b
  rw [num] at p f
  rw [first,Nat.mul_comm _ 8] at f
  let y:=setI a 23 (a.index 38)
  have z : Runs sc u (block [.mov 23 38]) a y 1:=straight sc u a _
  refine ⟨y,(((go.seq q).seq p).seq z).mono (by unfold locationFee;omega),⟨?_,f.field.trans g.field,
    f.val.trans g.val,f.res.trans g.res⟩,f.out⟩
  intro i l n j h
  unfold y
  rw [set_ne _ _ j,f.kept _ l h,g.keep _ l n j h]
  simp only [v,after,act]
  repeat rw [set_ne _ _ (by omega)]

#print axioms locationRun

end Rise

end Repair

end Files
end Yard
end Trim
end PortGauge
