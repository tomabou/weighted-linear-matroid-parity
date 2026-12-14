import PortChartGaugeTrimDeliver

/-! Two independently timed passes preserve the raw cut key before gate installation and the opposite endpoint before face compilation. All general-purpose registers needed by the host, including 22, survive. -/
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

namespace Backup
open Reroll (seek seekRun seekFee takeWord controlFloor)
variable {a₀ : Nat} {ds : List Nat} {o : Nat}

def fixed (i : Nat) := i<10 ∨ i=22 ∨ 49≤i
structure Frame (x y : Ctrl F P) (P₀ W : Nat) : Prop where
  ix : ∀i,fixed i→i<P₀ ∨ W≤i→y.index i=x.index i
  field : y.field=x.field
  value : y.value=x.value
  result : y.result=x.result

theorem Frame.refl (x : Ctrl F P) (P₀ W : Nat) : Frame x x P₀ W := ⟨fun _ _ _=>rfl,rfl,rfl,rfl⟩
theorem Frame.merge (a : Frame x y B J) (b : Frame y z J E) (l : B≤J) (r : J≤E) :
    Frame x z B E :=
  ⟨fun i h g=>(b.ix i h (by omega)).trans (a.ix i h (by omega)),
    b.field.trans a.field,b.value.trans a.value,b.result.trans a.result⟩

def load (t : Table) :=
  seek t ;;ₚ takeWord 1 18 ;;ₚ takeWord 1 26 ;;ₚ takeWord 5 27 ;;ₚ hop 27 1 1

def loadFee (n : Nat) := Reroll.seekFee n+(2+(2+(6+(physical n*4+2))))

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
theorem loadRun (sc : Scalars P) (t : Table) (u : Input F P)
    (dim : x.index 1=physical u.n) (a : Words x (control t u.n) p₀) :
    ∃y,Runs sc u (load t) x y (loadFee u.n) ∧ Frame x y (p₀.X+physical u.n) (p₀.X+physical u.n) ∧
      y.index 26=p₀.B ∧ y.index 18=p₀.E ∧ y.index 27=p₀.X+physical u.n := by
  obtain ⟨m,p,f,cur,h⟩ := seekRun sc t u dim
  have lo := controlFloor t u.n
  have im : Words m (control t u.n) p₀ := held a (y:=m) (fun _ l _=>f.same _ (by omega))
  obtain ⟨v₀,r₀,g₀,c₀,a₀,d₀,h₀⟩ := unitRun sc u 18 0 1 (by decide) cur lo im im.stop
  obtain ⟨v₁,r₁,g₁,c₁,a₁,d₁,h₁⟩ := unitRun sc u 26 1 1 (by decide) c₀ lo a₀ a₀.old
  obtain ⟨v₂,r₂,g₂,_,_,d₂,h₂⟩ := unitRun sc u 27 2 5 (by decide) c₁ lo a₁ a₁.labels
  have keep (i : Nat) (k : fixed i) : v₂.index i=x.index i := by
    unfold fixed at k
    rw [h₂ _ (by omega) (by omega),h₁ _ (by omega) (by omega),h₀ _ (by omega) (by omega),
      h _ (by omega) (by omega)]
  have n := (keep _ (by unfold fixed;decide)).trans dim
  let y := jumped v₂ 27 1 (v₂.index 1)
  have q : Runs sc u (hop 27 1 1) v₂ y (physical u.n*4+2) := by
    have q := hopRun sc u v₂ 27 1 1 (by decide) (by decide) (by decide)
    change Runs sc u _ _ y _ at q
    rw [n] at q;exact q
  have pass := Same.link f (g₀.link (g₁.link g₂))
  have eq (i : Nat) (l : i≠11) (r : i≠27) : y.index i=v₂.index i := by
    unfold y jumped;rw [set_ne _ _ l,set_ne _ _ r]
  refine ⟨y,p.seq (r₀.seq (r₁.seq (r₂.seq q))),⟨?_,pass.field,pass.val,pass.res⟩,
    (eq _ (by decide) (by decide)).trans ((h₂ _ (by decide) (by decide)).trans d₁),
    (eq _ (by decide) (by decide)).trans ((h₂ _ (by decide) (by decide)).trans
      ((h₁ _ (by decide) (by decide)).trans d₀)),?_⟩
  · intro i k _
    have z := k;unfold fixed at z
    exact (eq _ (by omega) (by omega)).trans (keep _ k)
  unfold y jumped
  rw [set_ne _ _ (by decide),set_eq,d₂,n]
  omega

#print axioms loadRun

end Backup
end Trim
end PortGauge
