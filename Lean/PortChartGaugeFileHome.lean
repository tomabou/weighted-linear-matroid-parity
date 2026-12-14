import PortChartGaugeFileMaterial

/-! Stable live-key layout. The physical slot map only needs to be injective on this epoch's live keys. It need not be their numerical identity nor their current list position after a retirement. -/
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

def priceAt (V : Nat) (f : Nat→Nat) (k : Nat) := slots V (f k)
def rank (w : Books P) : Nat→Nat := (Alias.compact 0 w.cs.reverse).put

structure Bind (x : Ctrl F P) (S F₀ U : Nat) (w : Books P) (k : Nat) : Prop where
  price : x.index F₀=S
  left : x.index (F₀+2)=U+(w.link k).1
  right : x.index (F₀+3)=U+(w.link k).2

structure Home (x : Ctrl F P) (n R V : Nat) (w : Books P)
    (f past : Nat→Nat) : Prop where
  distinct : w.cs.reverse.Nodup
  short : w.cs.length≤physical n
  inside : ∀k∈w.cs,f k<physical n
  unique : ∀i∈w.cs,∀j∈w.cs,f i=f j → i=j
  data : ∀k∈w.cs,Saved x (physical n) (priceAt V f k) (masks V (physical n) (f k))
    (PortScanArena.mark n R) (PortRole.bank n R) w k (past k)
  address : ∀i (h : i<w.cs.reverse.length),Bind x (priceAt V f w.cs.reverse[i])
    (links V (physical n) i) (PortRole.bank n R) w w.cs.reverse[i]

theorem rank_index (nd : v₀.cs.reverse.Nodup) (hi : i<v₀.cs.reverse.length) :
    rank v₀ v₀.cs.reverse[i]=i := by
  unfold rank
  have e:=Alias.first nd
  have p : i<(v₀.cs.reverse.map (Alias.compact 0 v₀.cs.reverse).put).length := by
    simpa only [List.length_map] using hi
  rw [← List.getElem_map _ (h:=p)]
  simp only [e,List.getElem_range]

theorem Home.prices (h : Home x n R V v₀ f past) :
    v₀.cs.reverse.Pairwise (fun l r=>exclude (priceAt V f l) (priceAt V f r) ∧
      exclude (priceAt V f l) (priceAt V f r+1)) := by
  refine List.Pairwise.imp_of_mem ?_ h.distinct
  intro i j ai aj n
  have sep : f i≠f j:=fun e=>n (h.unique _ (List.mem_reverse.mp ai) _ (List.mem_reverse.mp aj) e)
  unfold exclude priceAt slots;omega

theorem Home.interval (h : Home x n R V v₀ f past) (mk : k∈v₀.cs) :
    V≤priceAt V f k ∧ priceAt V f k+8≤V+8*physical n ∧
    V+16*physical n≤masks V (physical n) (f k) ∧
      masks V (physical n) (f k)+physical n≤V+16*physical n+physical n*physical n := by
  have p:=h.inside k mk
  have q:=Nat.mul_le_mul_left (physical n) p
  rw [Nat.mul_succ] at q
  unfold priceAt slots masks;omega

theorem Built.home (h : Built x (physical n) V (PortScanArena.mark n R) (PortRole.bank n R)
    (ledger a₀ b₀ v₀) b₀ v₀.cs.reverse) (nd : v₀.cs.reverse.Nodup)
    (len : v₀.cs.reverse.length≤physical n) :
    Home x n R V (ledger a₀ b₀ v₀) (rank (ledger a₀ b₀ v₀)) b₀.get := by
  let w:=ledger a₀ b₀ v₀
  have eq : w.cs.reverse=v₀.cs.reverse.map b₀.put:=List.map_reverse.symm
  have nd' : w.cs.reverse.Nodup:=eq.symm ▸ b₀.nodup.mpr nd
  have small : w.cs.reverse.length≤physical n:=by rw [eq,List.length_map];exact len
  have atCell (i : Nat) (e : i<w.cs.reverse.length) :
      Saved x (physical n) (priceAt V (rank w) w.cs.reverse[i])
        (masks V (physical n) (rank w w.cs.reverse[i]))
        (PortScanArena.mark n R) (PortRole.bank n R) w w.cs.reverse[i] (b₀.get w.cs.reverse[i]) ∧
      Bind x (priceAt V (rank w) w.cs.reverse[i]) (links V (physical n) i)
        (PortRole.bank n R) w w.cs.reverse[i] := by
    have g : i<v₀.cs.reverse.length:=by rw [eq,List.length_map] at e;exact e
    have id : w.cs.reverse[i]=b₀.put v₀.cs.reverse[i] := by simp only [eq,List.getElem_map]
    unfold priceAt slots masks links
    rw [rank_index nd' e,id,b₀.decode]
    obtain ⟨a,b⟩:=h.data i g
    exact ⟨a,b.price,b.left,b.right⟩
  refine ⟨nd',by simpa only [List.length_reverse] using small,?_,?_,?_,fun i e=>(atCell i e).2⟩
  · intro k mk
    exact Nat.lt_of_lt_of_le (Alias.short nd' |>.mpr (List.mem_reverse.mpr mk)) small
  · intro i _ j _ e
    exact (Alias.put_eq _).mp e
  intro k mk
  obtain ⟨i,e,rfl⟩:=List.mem_iff_getElem.mp (List.mem_reverse.mpr mk)
  exact (atCell i e).1

#print axioms Built.home
#print axioms Home.prices

end Files
end Yard
end Trim
end PortGauge
