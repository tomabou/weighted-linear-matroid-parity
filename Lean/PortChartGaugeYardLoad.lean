import PortChartGaugeYardGrow

/-! Reusable load-plus-counter path and staged unrolling of the static card, raw-axis and mask addresses. No pointer addition primitive is assumed. -/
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


def runUp (d s r k : Nat) := block [.mov d s] ;;ₚ hop d r k

structure Value (x y : Ctrl F P) (d i : Nat)  : Prop extends Same x y where
  out : y.index d=i
  kept : ∀j,j≠11 → j≠d → y.index j=x.index j

structure Header (x : Ctrl F P) (T N : Nat) : Prop where
  first : x.index 24=T
  bills : x.index 25=T+4*N
  axes : x.index 26=T+8*N
  masks : x.index 27=T+10*N

def pre := (runUp 25 24 1 4 ;;ₚ runUp 26 25 1 4) ;;ₚ runUp 27 26 1 2
def begin (t : Table) := start t ;;ₚ pre


variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem runUpRun (sc : Scalars P) (u : Input F P) (x : Ctrl F P) (d s r k : Nat)
    (ds : d≠r) (dd : ¬guard d) (dm : d≠11) (rm : r≠11) :
    ∃ y,Runs sc u (runUp d s r k) x y (x.index r*(k+3)+3) ∧
      Value x y d (x.index s+x.index r*k) := by
  let m:=setI x d (x.index s)
  have a : Runs sc u (block [.mov d s]) x m 1:=straight sc u x _
  have b:=hopRun sc u m d r k ds dm rm
  rw [show m.index r=x.index r from set_ne _ _ (Ne.symm ds)] at b
  let y:=jumped m d k (x.index r)
  have f (i : Nat) (l : i≠11) (j : i≠d) : y.index i=x.index i := by
    unfold y jumped m
    rw [set_ne _ _ l,set_ne _ _ j,set_ne _ _ j]
  refine ⟨y,(a.seq b).mono (by omega),⟨⟨?_,rfl,rfl,rfl⟩,?_,f⟩⟩
  · intro i h
    refine f i ?_ ?_
    · unfold guard at h;omega
    · rintro rfl;exact dd h
  unfold y jumped m
  rw [set_ne _ _ dm,set_eq,set_eq]

theorem preRun (sc : Scalars P) (u : Input F P)
    (a : x.index 24=T) (dim : x.index 1=N) :
    ∃y,Runs sc u pre x y (19*N+9) ∧ Same x y ∧ Header y T N := by
  obtain ⟨z,b,e⟩ := runUpRun sc u x 25 24 1 4 (by decide) (by unfold guard;omega) (by decide) (by decide)
  obtain ⟨v,c,g⟩ := runUpRun sc u z 26 25 1 4 (by decide) (by unfold guard;omega) (by decide) (by decide)
  obtain ⟨y,d,h⟩ := runUpRun sc u v 27 26 1 2 (by decide) (by unfold guard;omega) (by decide) (by decide)
  have f : z.index 1=N := (e.kept _ (by decide) (by decide)).trans dim
  have r : v.index 1=N := (g.kept _ (by decide) (by decide)).trans f
  refine ⟨y,((b.seq c).seq d).mono (by rw [f,r,dim];omega),
    (e.toSame.trans g.toSame).trans h.toSame,?_,?_,?_,?_⟩
  · rw [h.kept _ (by decide) (by decide),g.kept _ (by decide) (by decide),
      e.kept _ (by decide) (by decide),a]
  · rw [h.kept _ (by decide) (by decide),g.kept _ (by decide) (by decide),
      e.out,dim,a];omega
  · rw [h.kept _ (by decide) (by decide),g.out,e.out,f,dim,a];omega
  rw [h.out,g.out,e.out,f,r,dim,a];omega

theorem beginRun (sc : Scalars P) (sp : PortFreshBank.Space t u x)
    (a : Arena t u R x) (dim : x.index 1=physical u.n) (width₀ : x.index 5=width u.n) :
    ∃y,Runs sc u (begin t) x y (price u.n+(19*physical u.n+9)) ∧
      Same x y ∧ Header y (roof u.n R) (physical u.n) := by
  obtain ⟨v,g,b,e⟩ := startRun sc sp a dim width₀
  obtain ⟨y,c,j,k⟩ := preRun sc u e ((b.keep _ (by unfold guard;omega)).trans dim)
  exact ⟨y,g.seq c,b.trans j,k⟩

#print axioms beginRun

end Yard
end Trim
end PortGauge
