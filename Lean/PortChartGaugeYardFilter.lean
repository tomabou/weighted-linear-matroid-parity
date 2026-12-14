import PortChartGaugeYardChain

/-! A complete four-word descriptor traversal, retaining the order and charging all failed membership probes. -/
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

def scan (new : Bool) := loop (.le 88 36) (step new)
def passFee (N len count : Nat) := count*(12*N+7*len+53)+1


variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}


theorem scanRun (sc : Scalars P) (u : Input F P) (new : Bool)
    (v : Items x w₀ T N n H₀ ks) (addr : x.index 36=H₀)
    (halt : x.index 88=H₀+4*ks.length) (wide : 89≤T)
    (g : Raw x Y ys) (lo : 49≤Y) (hi : Y+ys.length≤T)
    (cur : x.index 28=Y) (last : x.index 20=Y+ys.length)
    (dim : x.index 1=N) (ptr : x.index 21=O) (dst : x.index 23=J) (mask : x.index 38=D)
    (start : T≤O) (sep : O+N≤J) (room : J+7*ks.length≤D) :
    ∃y,Runs sc u (scan new) x y (passFee N ys.length ks.length) ∧
      Span x y w₀ N n O J D (ks.filter (take new w₀ ys)) (H₀+4*ks.length) := by
  induction ks generalizing x J D H₀ with
  | nil=>
    have a : test x (.le 88 36) := by rw [test,halt,addr,List.length_nil];omega
    exact ⟨x,(Runs.stop sc u a (step new)).mono (by simp [passFee]),Part.skip dst mask,
      by simpa using addr⟩
  | cons k ks ih=>
    rw [List.length_cons] at halt room ⊢
    have a : ¬test x (.le 88 36) := by rw [test,halt,addr];omega
    obtain ⟨q,m,f⟩:=v.1
    obtain ⟨z,p,r⟩:=stepRun sc u new f addr g lo cur last dim ptr dst mask
      (by omega) start sep (by omega)
    let first := if take new w₀ ys k then [k] else []
    let rest := ks.filter (take new w₀ ys)
    have len : first.length≤1 := by unfold first;split <;>simp
    have back (i : Nat) (b : cold i) (l : i<T) : z.index i=x.index i :=
      r.keep _ b (by omega) (by omega) (by omega)
    have h₀ : z.index 88=H₀+4+4*ks.length := by rw [back _ (by unfold cold;decide) (by omega),halt];omega
    have leg : Raw z Y ys := rawMove g (fun _ l e=>back _ (by unfold cold;omega) (by omega))
    have ja : z.index 23=J+7*first.length := r.endJ
    have da : z.index 38=D+N*first.length := r.endD
    obtain ⟨y,b,t⟩:=ih (r.toStroke.items v.2 start (by omega) (by omega)) r.endH h₀ leg
      ((back 28 (by unfold cold;decide) (by omega)).trans cur)
      ((back 20 (by unfold cold;decide) (by omega)).trans last)
      ((back 1 (by unfold cold;decide) (by omega)).trans dim)
      ((back 21 (by unfold cold;decide) (by omega)).trans ptr) ja da (by omega) (by omega)
    have rl : rest.length≤ks.length:=List.length_filter_le _ _
    have join : Part x y w₀ N n O J D (first++rest) :=
      Part.append (ks:=first) (ys:=rest) r.toPart t.toPart (by omega) sep (by omega)
    have splitAt : (k::ks).filter (take new w₀ ys) = first++rest := by
      unfold first rest
      rw [List.filter_cons];split <;>rfl
    rw [splitAt]
    refine ⟨y,(Runs.again a p b).mono ?_,join,?_⟩
    · rw [passFee,passFee,Nat.succ_mul ks.length];omega
    rw [t.endH];omega

#print axioms scanRun

end Ink

end Yard
end Trim
end PortGauge
