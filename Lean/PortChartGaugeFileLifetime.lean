import PortChartGaugeFileMirror

/-! A persistent two-word directory header and old/new key evidence. Re-arming never reallocates a signed price, a bit mask, or a route stripe. -/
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

structure Registry (x : Ctrl F P) (N R V d : Nat) : Prop where
  base : x.index (rootCell R N)=V
  endAt : x.index (rootCell R N+1)=V+8*N+4*d

def clearOf (R V N d i : Nat) :=
  (i<10 ∨ 49≤i ∧ (i<83 ∨ 90<i)) ∧ i≠zeroCell R N ∧ ¬flags (V+8*N) d i

structure Preserved (x y : Ctrl F P) (R V N d : Nat) : Prop where
  keep : ∀i,clearOf R V N d i → y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem Preserved.refl (x : Ctrl F P) (R V N d : Nat) : Preserved x x R V N d :=
  ⟨fun _ _=>rfl,rfl,rfl,rfl⟩

theorem Preserved.untouched (h : Untouched x y 10 48) (R V N d : Nat) :
    Preserved x y R V N d :=
  ⟨fun _ e=>h.same _ (by obtain ⟨k,_,_⟩:=e;omega),h.field,h.val,h.res⟩

theorem Preserved.trans (h : Preserved x y R V N d) (g : Preserved y z R V N d) :
    Preserved x z R V N d :=
  ⟨fun i e=>(g.keep _ e).trans (h.keep i e),g.field.trans h.field,g.val.trans h.val,
    g.res.trans h.res⟩

theorem Routed.preserves (q : Routed x y (V+8*N) d) :
    Preserved x y R V N d :=
  ⟨fun _ e=>q.keep _ (by obtain ⟨k,_,_⟩:=e;unfold stable;omega) e.2.2,q.field,q.val,q.res⟩

theorem Registry.move (h : Registry x N R V d) (p : Preserved x y R V N d)
    (space : Space R V T N d) :
    Registry y N R V d := by
  have a:=space.nonzero
  have b:=space.upper
  have k (i : Nat) (l : rootCell R N≤i) (r : i≤rootCell R N+1) :
      y.index i=x.index i :=
    p.keep _ (by unfold rootCell at l r;unfold clearOf zeroCell flags;omega)
  exact ⟨(k _ (by omega) (by omega)).trans h.base,(k _ (by omega) (by omega)).trans h.endAt⟩

theorem Mirror.move (h : Mirror x N U V ms)
    (k : ∀i,mirror V N≤i → i<V+16*N → y.index i=x.index i) : Mirror y N U V ms := by
  unfold mirror at k
  constructor
  · intro i l;rw [k _ (by unfold mirror;omega) (by unfold mirror;omega),h.mark _ l]
  intro i l;rw [k _ (by unfold auxBase;omega) (by unfold auxBase;omega),h.addr _ l]

theorem Preserved.stage (h : Preserved x y R V N d) (s : Space R V T N d)
    (i : Nat) (l : 91≤i) (e : i<zeroCell R N ∨ zeroCell R N<i)
    (a : i<V+8*N ∨ V+12*N≤i) : y.index i=x.index i := by
  have :=s.length
  exact h.keep _ (by unfold clearOf flags;omega)

theorem Preserved.home (q : Preserved x y R V (physical n) v₀.cs.length)
    (s : Space R V T (physical n) v₀.cs.length)
    (h : Home x n R V v₀ f past) : Home y n R V v₀ f past := by
  have a:=s.nonzero
  have b:=s.upper
  have d:=s.length
  refine ⟨h.distinct,h.short,h.inside,h.unique,?_,?_⟩
  · intro k m
    obtain ⟨lo,hi,u,_⟩:=h.interval m
    refine (h.data k m).move ?_ ?_ ?_
    · intro i x y;exact q.stage s _ (by omega) (by unfold zeroCell;omega) (by omega)
    · intro i x y;exact q.stage s _ (by omega) (by unfold zeroCell;omega) (by omega)
    simp only [Deck.value,q.val]
  intro i e
  have x:=h.address i e
  have k (j : Nat) (l : j=0 ∨ j=2 ∨ j=3) :=
    q.keep (links V (physical n) i+j) (by
      unfold links clearOf zeroCell flags
      omega)
  exact ⟨(k 0 (by decide)).trans x.price,(k 2 (by decide)).trans x.left,(k 3 (by decide)).trans x.right⟩

theorem Preserved.authority (q : Preserved x y R V (physical n) v₀.cs.length)
    (h : Authority x n R V v₀ d₁ ms f past) : Authority y n R V v₀ d₁ ms f past := by
  have a:=h.space.nonzero
  have b:=h.space.upper
  refine ⟨q.home h.space h.toHome,h.space,h.dir.copy ?_,h.link,h.keys.move ?_⟩
  · intro i l r
    unfold PortArm.limit PortScanArena.mark at l r
    exact q.stage h.space _ (by omega) (by unfold zeroCell;omega) (by omega)
  intro i l r
  unfold mirror at l
  exact q.stage h.space _ (by omega) (by unfold zeroCell;omega) (by omega)

#print axioms Preserved.authority

end Repair

end Files
end Yard
end Trim
end PortGauge
