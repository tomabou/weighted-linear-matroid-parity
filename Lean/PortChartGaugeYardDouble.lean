import PortChartGaugeYardFilter

/-! Both passes use the same input deck. The old/new boundary and the final card end are produced by copying the actual advancing head. -/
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

theorem Part.mark (f : Part x y w₀ N n O J D ks) (lo : 49≤O) (l : O≤J) (m : J≤D)
    (r : i=33 ∨ i=34) (p : Nat) : Part (setI x i p) (setI y i p) w₀ N n O J D ks := by
  have a : ∀z : Ctrl F P,∀j,49≤j → (setI z i p).index j=z.index j := fun _ _ _=>set_ne _ _ (by omega)
  refine ⟨⟨?_,f.val,f.field,f.res,?_,f.cards.keep (fun _ _ _=>a _ _ (by omega))
    (fun _ _ _=>a _ _ (by omega)),f.prices.move rfl⟩,
    (set_ne _ _ (by omega)).trans f.endJ,(set_ne _ _ (by omega)).trans f.endD,?_⟩
  · intro j e d t h
    by_cases u₀ : j=i
    · rw [u₀,set_eq,set_eq]
    rw [set_ne _ _ u₀,set_ne _ _ u₀]
    exact f.keep _ e d t h
  · intro j l
    have b (z : Ctrl F P) : pair (setI z i p) O j=pair z O j :=
      pairMove (N:=N) (fun _ _ _=>a _ _ (by omega)) l
    rw [b,b,f.pairAt _ l]
  rw [set_ne _ _ (by omega),set_ne _ _ (by omega),f.amount]

def again := block [.mov 33 23,.mov 36 86]
def dual := (scan false ;;ₚ again) ;;ₚ (scan true ;;ₚ block [.mov 34 23])
def dualFee (N len count : Nat) := 2*passFee N len count+3

def anchored (x : Ctrl F P) (J i j : Nat) := setI (setI x 33 (J+7*i)) 34 (J+7*i+7*j)

structure Joined (x y : Ctrl F P) (w : Books P) (N n O J D : Nat) (rs cs : List Nat) :
    Prop extends Part (anchored x J rs.length cs.length) y w N n O J D (rs++cs) where
  middle : y.index 33=J+7*rs.length
  stop : y.index 34=J+7*rs.length+7*cs.length


variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}


theorem dualRun (sc : Scalars P) (u : Input F P)
    (v : Items x w₀ T N n H₀ ks) (addr : x.index 36=H₀) (station : x.index 86=H₀)
    (halt : x.index 88=H₀+4*ks.length) (wide : 89≤T)
    (g : Raw x Y ys) (lo : 49≤Y) (hi : Y+ys.length≤T)
    (cur : x.index 28=Y) (last : x.index 20=Y+ys.length)
    (dim : x.index 1=N) (ptr : x.index 21=O) (dst : x.index 23=J) (mask : x.index 38=D)
    (start : T≤O) (sep : O+N≤J) (room : J+7*ks.length≤D)
    (s : 7≤N) (old : ks.filter (take false w₀ ys)=rs)
    (new : ks.filter (take true w₀ ys)=cs) (count : rs.length+cs.length=ks.length) :
    ∃y,Runs sc u dual x y (dualFee N ys.length ks.length) ∧ Joined x y w₀ N n O J D rs cs := by
  obtain ⟨z,p,a⟩:=scanRun sc u false v addr halt wide g lo hi cur last dim ptr dst mask start sep room
  rw [old] at a
  let b:=setI z 33 (z.index 23)
  let m:=setI b 36 (z.index 86)
  have e : Runs sc u again z m 2:=straight sc u z [.mov 33 23,.mov 36 86]
  have back (i : Nat) (l : i<T) (r : cold i) (t : i≠33) : m.index i=x.index i := by
    unfold m b
    rw [set_ne _ _ (by unfold cold at r;omega),set_ne _ _ t]
    exact a.keep _ r (by omega) (by omega) (by omega)
  have m₀ : Untouched b m 36 36 :=
    ⟨fun _ h=>set_ne _ _ (by omega),rfl,rfl,rfl⟩
  have first : Part (setI x 33 (J+7*rs.length)) m w₀ N n O J D rs := by
    have f : Part (setI x 33 (J+7*rs.length)) b w₀ N n O J D rs := by
      unfold b
      rw [a.endJ]
      exact a.toPart.mark (by omega) (by omega) (by omega) (.inl rfl) _
    exact f.bumped m₀ (by omega) (by omega) (by omega)
  have data : Items m w₀ T N n H₀ ks:=v.move
    (fun _ _ _=>back _ (by omega) (by unfold cold;omega) (by omega))
    (fun _ _=>a.val _ (by omega))
  have orig : m.index 36=H₀ := by
    unfold m
    rw [set_eq,a.keep _ (by unfold cold;decide) (by omega) (by omega) (by omega),station]
  have leg : Raw m Y ys := rawMove g (fun _ l d=>back _ (by omega) (by unfold cold;omega) (by omega))
  have larger := Nat.mul_le_mul_right rs.length s
  obtain ⟨r,q,c⟩:=scanRun sc u true data orig
    ((back 88 (by omega) (by unfold cold;decide) (by decide)).trans halt) wide leg lo hi
    ((back 28 (by omega) (by unfold cold;decide) (by decide)).trans cur)
    ((back 20 (by omega) (by unfold cold;decide) (by decide)).trans last)
    ((back 1 (by omega) (by unfold cold;decide) (by decide)).trans dim)
    ((back 21 (by omega) (by unfold cold;decide) (by decide)).trans ptr)
    first.endJ first.endD start (by omega) (by omega)
  rw [new] at c
  have combined:=first.append c.toPart (by omega) sep (by omega)
  have stop : r.index 23=J+7*rs.length+7*cs.length:=c.endJ
  let y:=setI r 34 (r.index 23)
  have done : Runs sc u (block [.mov 34 23]) r y 1:=straight sc u r _
  refine ⟨y,((p.seq e).seq (q.seq done)).mono (by unfold dualFee;omega),?_,?_,?_⟩
  · unfold y anchored
    rw [stop]
    exact combined.mark (by omega) (by omega) (by omega) (.inr rfl) _
  · unfold y
    rw [set_ne _ _ (by decide),combined.keep _ (by unfold cold;decide) (by omega) (by omega) (by omega),set_eq]
  exact (set_eq _ _ _).trans stop

#print axioms dualRun

end Ink

end Yard
end Trim
end PortGauge
