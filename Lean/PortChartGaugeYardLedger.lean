import PortChartGaugeYardOpen

/-! From concrete low immutable descriptors and a walk to the exact dense link / mask / fee representation expected by the pre-pivot strip builder. -/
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

namespace Ink
open PortChart.Exit (Books)
open PortTwin.Masks (Draft drafts)
variable {w₀ : Books P} {L₀ ks₀ : List Nat} {R₁ T₁ O N₀ P₀ H₀ : Nat} {copy : Bool}

structure Archive (x y : Ctrl F P) (w : Books P) (T N n J D : Nat) (rs cs : List Nat) : Prop where
  keep : ∀i,held i → i<T+N ∨ T+2*N≤i → i<J ∨ J+7*(rs.length+cs.length)≤i →
    i<D ∨ D+N*(rs.length+cs.length)≤i → y.index i=x.index i
  val : ∀i,i<J ∨ J+7*(rs.length+cs.length)≤i → y.value i=x.value i
  field : y.field=x.field
  res : y.result=x.result
  links : PortTwin.Masks.Raw N T n w y
  cards : drafts N n w y J D (rs++cs)
  due : charges y w.q J (rs++cs)
  middle : y.index 33=J+7*rs.length
  stop : y.index 34=J+7*rs.length+7*cs.length
  amount : y.index 30=rs.length+cs.length

theorem archived (a : Primed x y w₀ T N n)
    (b : Joined y z w₀ N n (T+N) J D rs cs) (src : Dormant copy x w₀ T N n Z)
    (wide : 89≤T) (even : N%2=0) (perm : (rs++cs).Perm w₀.cs) :
    Archive x z w₀ T N n J D rs cs := by
  have hi (i : Nat) (h : held i) :
      (anchored y J rs.length cs.length).index i=y.index i := by
    unfold anchored
    unfold held guard at h
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega)]
  refine ⟨?_,?_,b.field.trans a.field,b.res.trans a.res,
    ⟨by omega,?_,src.room,even⟩,b.cards,b.prices,b.middle,b.stop,?_⟩
  · intro i g l r s
    have e : cold i := by unfold cold;unfold held guard at g;omega
    exact (b.keep _ e (by omega) (by rw [List.length_append];exact r)
      (by rw [List.length_append];exact s)).trans ((hi i g).trans (a.keep i g l))
  · intro i l
    exact (b.val _ (by rw [List.length_append];exact l)).trans (congrFun a.val i)
  · intro j r
    have e : pair z (T+N) j=w₀.link j := by
      rw [b.pairAt _ (by omega)]
      split
      · rfl
      next h =>
        rw [pairMove (N:=N) (x:=y) (fun _ _ _=>hi _ (by unfold held guard;omega)) (by omega)]
        exact a.data j r (fun m=>h (perm.mem_iff.mpr m))
    exact ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩
  rw [b.amount,List.length_append]
  change y.index 30+_=_
  rw [a.init,Nat.zero_add]

def write (copy : Bool) := prime copy ;;ₚ dual
def writeFee (N len count : Nat) := 4*len+11*N+32+dualFee N len count


variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}


theorem writeRun (sc : Scalars P) (u : Input F P)
    (src : Dormant copy x w₀ T N n Z) (v : Items x w₀ T N n (x.index 86) w₀.cs.reverse)
    (halt : x.index 88=x.index 86+4*w₀.cs.reverse.length) (wide : 89≤T)
    (g : Raw x Y ys) (lo : 49≤Y) (hi : Y+ys.length≤T)
    (cur : x.index 28=Y) (len : x.index 22=ys.length) (dim : x.index 1=N)
    (z : x.index 35=Z) (l : 49≤Z) (q : Z+17<T)
    (t : x.index 24=T) (dst : x.index 25=J) (mask : x.index 27=D)
    (sep : T+2*N≤J) (room : J+7*w₀.cs.length≤D)
    (s : 7≤N) (even : N%2=0) (old : w₀.cs.reverse.filter (take false w₀ ys)=rs)
    (new : w₀.cs.reverse.filter (take true w₀ ys)=cs) (perm : (rs++cs).Perm w₀.cs) :
    ∃y,Runs sc u (write copy) x y (writeFee N ys.length w₀.cs.length) ∧
      Archive x y w₀ T N n J D rs cs := by
  obtain ⟨m,p,a⟩:=primeRun sc u src z l q wide t dim
  rw [len] at p
  have f : Items m w₀ T N n (x.index 86) w₀.cs.reverse := v.move
    (fun _ _ _=>a.keep _ (by unfold held guard;omega) (by omega)) (fun _ _=>congrFun a.val _)
  have leg : Raw m Y ys:=rawMove g (fun _ _ _=>a.keep _ (by unfold held guard;omega) (by omega))
  have last : m.index 20=Y+ys.length:=by rw [a.walk,cur,len]
  have c:=perm.length_eq
  rw [List.length_append] at c
  obtain ⟨y,r,b⟩:=dualRun sc u f a.addr
    (a.keep _ (by unfold held guard;decide) (by omega))
    ((a.keep _ (by unfold held guard;decide) (by omega)).trans halt) wide leg lo hi
    ((a.keep _ (by unfold held guard;decide) (by omega)).trans cur) last
    ((a.keep _ (by unfold held guard;decide) (by omega)).trans dim) a.dict
    (a.dest.trans dst) (a.mask.trans mask) (by omega) (by omega)
    (by rw [List.length_reverse];exact room) s old new (by rw [List.length_reverse];exact c)
  rw [List.length_reverse] at r
  exact ⟨y,p.seq r,archived a b src wide even perm⟩

#print axioms writeRun

end Ink

end Yard
end Trim
end PortGauge
