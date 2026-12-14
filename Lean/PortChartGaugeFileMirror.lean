import PortChartGaugeFileRefer

/-! Interpret the forwarded references against the current owner directory. Forwarding works when arbitrary prior paint bits are live and even after a different node became owner. -/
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

def role (U : Nat) (a : Option Nat) := (a.map (fun i=>U+i)).getD 0

structure Mirror (x : Ctrl F P) (N U V : Nat) (ms : Nat→Option Nat) : Prop where
  mark : ∀ i,i<N → x.index (mirror V N+i)=role U (ms i)
  addr : ∀ i,i<N → x.index (auxBase V N+i)=mirror V N+i

abbrev base (n R : Nat) := offset (PortScanArena.mark n R) (physical n)

abbrev Inputs (x : Ctrl F P) (n R V d : Nat) :=
  InputRegs x (base n R) (auxBase V (physical n)) (V+8*physical n) (physical n) d

def leader (w : Books P) (a : ForestLine.Executable.Desk F P) (k : Nat) : Nat :=
  a.s.g.block (w.link k).1

structure Authority (x : Ctrl F P) (n R V : Nat) (v : Books P)
    (desk : ForestLine.Executable.Desk F P) (ms : Nat→Option Nat)
    (f past : Nat→Nat) : Prop extends Home x n R V v f past where
  space : Space R V (roof n R) (physical n) v.cs.length
  dir : Directory (PortScanArena.mark n R) (physical n) x desk.s
  link : ∀k∈v.cs,(v.link k).1<physical n
  keys : Mirror x (physical n) (PortRole.bank n R) V ms

theorem Authority.paths (a : Authority x n R V v₀ d₁ ms f past)
    (e : i<v₀.cs.reverse.length) :
    Route x (base n R) (V+8*physical n) (physical n) i (leader v₀ d₁ v₀.cs.reverse[i]) := by
  let k:=v₀.cs.reverse[i]
  have mk : k∈v₀.cs:=List.mem_reverse.mp (List.getElem_mem e)
  have h:=a.data k mk
  have g:=a.link k mk
  have r : x.index (V+8*physical n+4*i)=priceAt V f k:=(a.address i e).price
  have q:=(a.toHome.interval mk).2.1
  have l:=(a.toHome.interval mk).1
  have b:=a.space.upper
  have j:=a.space.nonzero
  have t:=a.dir.slots.addr _ g
  have bound:=a.dir.slots.bounded _ g
  change Route _ _ _ _ _ (leader _ _ k)
  refine ⟨?_,?_,?_,?_,?_,bound⟩
  · rw [r];unfold base offset PortScanArena.mark;omega
  · rw [r];omega
  · rw [r,h.vertex];unfold slot PortScanArena.mark;omega
  · rw [r,h.vertex];unfold slot base offset;omega
  rw [r,h.vertex,t];rfl

theorem Routed.address (q : Routed x y D d) (_low : 49≤D) (i : Nat)
    (g : i<30 ∨ 36<i) (e : i<D ∨ D+4*d≤i) :
    y.index i=x.index i := q.keep _ g (by unfold flags;omega)

theorem Authority.markers (a : Authority x n R V v₀ d₁ ms f past)
    (fwd : ∀ i j,i<v₀.cs.length → Route x (base n R) (V+8*physical n) (physical n) i j →
        y.index (V+8*physical n+4*i+1)=x.index (auxBase V (physical n)+j))
    (q : Routed x y (V+8*physical n) v₀.cs.length) :
    Markers y n R V v₀ d₁ ms := by
  have pos:=a.space.nonzero
  have l:=a.space.length
  have b:=a.space.upper
  have p (i : Nat) (e : i<v₀.cs.reverse.length) :
      y.index (links V (physical n) i+1)=
        mirror V (physical n)+leader v₀ d₁ v₀.cs.reverse[i] := by
    have r:=a.paths e
    exact (fwd _ _ (by simpa only [List.length_reverse] using e) r).trans (a.keys.addr _ r.bound)
  refine ⟨?_,?_⟩
  · intro i e;rw [p _ e];unfold mirror;omega
  intro i e
  have k:=(a.paths e).bound
  rw [p _ e,q.address (by omega) _ (by unfold mirror;omega) (by unfold mirror;omega)]
  exact a.keys.mark _ k

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem repairRun (sc : Scalars P) (u : Input F P)
    (a : Authority x n R V v₀ d₁ ms f past) (h : Inputs x n R V v₀.cs.length) :
    ∃ y,Runs sc u update x y (38*physical n+13) ∧
      Routed x y (V+8*physical n) v₀.cs.length ∧ Markers y n R V v₀ d₁ ms := by
  have pos:=a.space.nonzero
  have l:=a.space.length
  have b:=a.space.upper
  have valid (i : Nat) (e : i<v₀.cs.length) :
      ∃ j,Route x (base n R) (V+8*physical n) (physical n) i j :=
    ⟨_,a.paths (by simpa only [List.length_reverse] using e)⟩
  obtain ⟨y,r,q,s⟩:=updateRun sc u h (by unfold base offset PortScanArena.mark;omega)
    (by unfold base offset PortScanArena.mark;omega) (by unfold auxBase;omega) valid
  exact ⟨y,r.mono (by omega),q,a.markers s q⟩

#print axioms repairRun

end Repair

end Files
end Yard
end Trim
end PortGauge
