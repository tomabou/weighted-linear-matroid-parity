import PortChartGaugeRiseScan

/-! Recover the current position, scan actual live descriptors in storage order and obtain the logical spare key, even when earlier cuts have retired. -/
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

def begin (t : Table) := ((readCmd t ;;ₚ PortFreshBank.address t) ;;ₚ runUp 35 30 1 8) ;;ₚ
  (block [.lit 15 0] ;;ₚ walk)
def beginFee (N : Nat) := readFee N+(42*N+25)+(N*11+3)+(1+fee N)

structure Start (x : Ctrl F P) (t : Table) (u : Input F P) (R V : Nat) (w : Books P) : Prop
    extends Root x R (physical u.n) V w.cs.length where
  roster : x.index 12=extent t u
  fresh : x.index 15=Desk.spare w.cs

theorem openSpace (q : Untouched x y 10 48)
    (p : PortFreshBank.Space t u x) : PortFreshBank.Space t u y := by
  have l:=PortFreshBank.before t u
  refine ⟨⟨(q.same _ (by omega)).trans p.dim,(q.same _ (by omega)).trans p.pairs,p.small,?_⟩,
    (q.same _ (by omega)).trans p.rank,?_,p.even,p.legal⟩
  · rw [q.same _ (by omega)];exact p.room
  rw [q.same _ (by omega)];exact p.high


variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem beginRun (sc : Scalars P) (sp : PortFreshBank.Space t u x)
    (a : Arena t u R x) (dim : x.index 1=physical u.n)
    (reg : Registry x (physical u.n) R V v₀.cs.length)
    (h : Home x u.n R V v₀ f past) (s : Space R V T (physical u.n) v₀.cs.length) :
    ∃y,Runs sc u (begin t) x y (beginFee (physical u.n)) ∧
      Untouched x y 10 48 ∧ Start y t u R V v₀ := by
  obtain ⟨v,b,g,l⟩:=readRun sc sp a dim reg s.nonzero
  obtain ⟨q,p,i,_,roster,_,_⟩:=PortFreshBank.addressRun sc (openSpace g sp)
  obtain ⟨z,c,k⟩:=runUpRun sc u q 35 30 1 8 (by decide) (by unfold guard;decide)
    (by decide) (by decide)
  have e: q.index 1=physical u.n:=(i.same _ (by decide)).trans l.dim
  have eq: q.index 30=V:=(i.same _ (by decide)).trans l.mine
  rw [e,eq,Nat.mul_comm (physical u.n) 8] at k
  rw [e] at c
  let m:=setI z 15 0
  have r : Runs sc u (block [.lit 15 0]) z m 1:=straight sc u z _
  have pre : Untouched x m 10 48:=by
    refine ⟨?_,k.field.trans (i.field.trans g.field),k.val.trans (i.val.trans g.val),
      k.res.trans (i.res.trans g.res)⟩
    intro j lj
    unfold m;rw [set_ne _ _ (by omega),k.kept _ (by omega) (by omega),i.same _ (by omega),g.same _ lj]
  have fix (j : Nat) (lj : j≠11 ∧ j≠15 ∧ j≠35) : m.index j=q.index j:=by
    unfold m;rw [set_ne _ _ (by omega),k.kept _ (by omega) (by omega)]
  have top:=s.upper
  have big:=s.nonzero
  have entry (j : Nat) (e : j<v₀.cs.reverse.length) :
      m.index (V+8*physical u.n+4*j)=priceAt V f v₀.cs.reverse[j] :=
    (pre.same _ (by omega)).trans (h.address _ e).price
  have gt (j : Nat) (e : j<v₀.cs.reverse.length) : 49≤m.index (V+8*physical u.n+4*j):=by
    rw [entry _ e]
    have :=h.interval (List.mem_reverse.mp (List.getElem_mem e))
    omega
  have dat : recorded m (V+8*physical u.n) v₀.cs.reverse:=by
    intro j e
    have :=gt j e
    rw [pre.same _ (by omega),entry _ e]
    exact (h.data _ (List.mem_reverse.mp (List.getElem_mem e))).name
  have ptr : m.index 35=V+8*physical u.n:=k.out
  have endAt : m.index 40=V+8*physical u.n+4*v₀.cs.length:=
    (fix _ (by decide)).trans ((i.same _ (by decide)).trans l.stop)
  obtain ⟨y,d,w,filled⟩:=walkRun sc u ptr (by rw [endAt,List.length_reverse]) (by omega) dat gt
  have post:=fun j (lj : quiet j) => (w.ix _ lj)
  have len:=h.short
  have zero : m.index 15=0:=rfl
  refine ⟨y,(((b.seq p).seq c).seq (r.seq d)).mono ?_,⟨fun j l=>(w.ix _ (by unfold quiet;omega)).trans
    (pre.same j l),w.field.trans pre.field,w.val.trans pre.val,w.res.trans pre.res⟩,
    ⟨(post _ (by unfold quiet;decide)).trans ((fix _ (by decide)).trans e),
      (post _ (by unfold quiet;decide)).trans ((fix _ (by decide)).trans eq),
      (post _ (by unfold quiet;decide)).trans ((fix _ (by decide)).trans
        ((i.same _ (by decide)).trans l.base)),(post _ (by unfold quiet;decide)).trans endAt⟩,
    (post _ (by unfold quiet;decide)).trans ((fix _ (by decide)).trans roster),?_⟩
  · unfold beginFee fee
    rw [List.length_reverse];omega
  rw [filled,zero,spareReversed];omega

#print axioms beginRun

end Rise

end Repair

end Files
end Yard
end Trim
end PortGauge
