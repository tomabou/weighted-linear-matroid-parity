import PortChartGaugeFileSafe

/-! One complete fixed-region persistent cap setup from the preexisting role/mark arrays and a loaded epoch. No role, mark pointer, q pointer, mask, sentinel, history word or endpoint address in the recycled interval is trusted. -/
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
variable {rr : PortRoster.Roster}


variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}


structure Ready (t : Table) (u : Input F P) (R : Nat) (x : Ctrl F P) (s : Store F)
    (rr : PortRoster.Roster) (v : Books P) (desk : ForestLine.Executable.Desk F P)
    (ms : Nat→Option Nat) (f past : Nat→Nat) : Prop where
  plan : Plan t u R x rr desk
  live : Live t u s x
  tags : Tagged (PortScanArena.mark u.n R) (physical u.n) x ms
  reg : Registry x (physical u.n) R (vault u.n R) v.cs.length
  bank : Authority x u.n R (vault u.n R) v desk ms f past

def empty (t : Table) := locate t ;;ₚ runUp 26 31 1 8
def emptyFee (n : Nat) := vaultFee n+(physical n*11+3)
def blank (t : Table) := empty t ;;ₚ commit t
def blankFee (n : Nat) := emptyFee n+commitFee n
def renew (t : Table) := Files.cmd t ;;ₚ commit t
def renewFee (n : Nat) := Files.fee n+commitFee n

theorem ready (sc : Scalars P) (a : Plan t u R x rr d₁) (q : Live t u s x)
    (tags : Tagged (PortScanArena.mark u.n R) (physical u.n) x ms)
    (sm : Bounded (physical u.n) ms)
    (home : Home x u.n R (vault u.n R) v₀ f past)
    (endAt : x.index 26=vault u.n R+8*physical u.n+4*v₀.cs.length)
    (link : ∀k∈v₀.cs,(v₀.link k).1<physical u.n) :
    ∃ y,Runs sc u (commit t) x y (commitFee u.n) ∧
      Safe x y R (vault u.n R) (physical u.n) ∧ Ready t u R y s rr v₀ d₁ ms f past := by
  have z:=space (Nat.lt_of_lt_of_le a.space.legal.1 a.space.legal.2) home.short R
  obtain ⟨y,b,e,r,k⟩:=commitRun sc a.space a.arena a.size q.live.factors.inner endAt home.short tags sm
  have p:=e.safe z
  have a' :=p.plan z a
  exact ⟨y,b,p,a',p.live z a.arena q,p.tags z tags,r,e.home z home,z,a'.dir,link,k⟩

theorem blankRun (sc : Scalars P) (a : Plan t u R x rr d₁) (q : Live t u s x)
    (tags : Tagged (PortScanArena.mark u.n R) (physical u.n) x ms)
    (sm : Bounded (physical u.n) ms) (none : v₀.cs=[]) :
    ∃ y,Runs sc u (blank t) x y (blankFee u.n) ∧
      Safe x y R (vault u.n R) (physical u.n) ∧
      Ready t u R y s rr v₀ d₁ ms (rank v₀) id := by
  have z:=space (Nat.lt_of_lt_of_le a.space.legal.1 a.space.legal.2) (Nat.zero_le (physical u.n)) R
  obtain ⟨v,b,h,_,base⟩:=locateRun sc a.space a.arena a.size q.live.factors.inner
  obtain ⟨m,c,k⟩:=runUpRun sc u v 26 31 1 8 (by decide) (by unfold guard;omega) (by decide) (by decide)
  have dim : v.index 1=physical u.n:=(h.same _ (by decide)).trans a.size
  rw [dim] at c
  have e : Untouched x m 10 48:=
    ⟨fun i l=>(k.kept _ (by omega) (by omega)).trans (h.same _ (by omega)),
      k.field.trans h.field,k.val.trans h.val,k.res.trans h.res⟩
  have hold:=Safe.untouched e R (vault u.n R) (physical u.n)
  have home : Home m u.n R (vault u.n R) v₀ (rank v₀) id := by
    constructor <;> simp [none]
  have endAt : m.index 26=vault u.n R+8*physical u.n+4*v₀.cs.length := by
    rw [k.out,dim,base,none,Nat.mul_comm (physical u.n) 8];simp
  obtain ⟨y,d,fg,auth⟩:=ready sc (hold.plan z a) (hold.live z a.arena q) (hold.tags z tags)
    sm home endAt (by simp [none])
  exact ⟨y,(b.seq c).seq d,hold.trans fg,auth⟩

theorem renewRun (sc : Scalars P) (a : Plan t u R x rr d₁) (q : Live t u s x)
    (tags : Tagged (PortScanArena.mark u.n R) (physical u.n) x ms)
    (sm : Bounded (physical u.n) ms) (ctrl : Words x (control t u.n) p₀)
    (fn : Fenced t u R b p₀)
    (st : Stamped x (physical u.n) v₀ a₀ b₀ p₀.B (p₀.X+physical u.n) p₀.R v₀.cs.reverse)
    (num : v₀.cs.reverse.length=(b.old++b.new).length) (short : v₀.cs.reverse.length≤physical u.n)
    (nd : v₀.cs.reverse.Nodup)
    (bound : ∀k∈v₀.cs,((ledger a₀ b₀ v₀).link (b₀.put k)).1<physical u.n ∧
      ((ledger a₀ b₀ v₀).link (b₀.put k)).2<physical u.n) :
    ∃ y,Runs sc u (renew t) x y (renewFee u.n) ∧
      Safe x y R (vault u.n R) (physical u.n) ∧
      Ready t u R y s rr (ledger a₀ b₀ v₀) d₁ ms (rank (ledger a₀ b₀ v₀)) b₀.get := by
  have z:=space (Nat.lt_of_lt_of_le a.space.legal.1 a.space.legal.2) short R
  obtain ⟨v,c,h,e⟩:=material sc a.space a.arena a.size q.live.factors.inner ctrl fn st num short bound
  have hold:=Held.safe h z
  have home:=e.home nd short
  have stop : v.index 26=vault u.n R+8*physical u.n+4*(ledger a₀ b₀ v₀).cs.length := by
    rw [e.deck];simp only [ledger,List.length_reverse,List.length_map]
  have valid (k : Nat) (p : k∈(ledger a₀ b₀ v₀).cs) : ((ledger a₀ b₀ v₀).link k).1<physical u.n := by
    obtain ⟨j,r,rfl⟩:=List.mem_map.mp p
    exact (bound j r).1
  obtain ⟨y,d,fg,auth⟩:=ready sc (hold.plan z a) (hold.live z a.arena q) (hold.tags z tags)
    sm home stop valid
  exact ⟨y,c.seq d,hold.trans fg,auth⟩

#print axioms blankRun
#print axioms renewRun

end Repair

end Files
end Yard
end Trim
end PortGauge
