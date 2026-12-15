import PortChartGaugeCache

/-! The staging contract contains only the physical geometry: raw labels, masks and addresses. In particular it does not constrain any score-bank contents, donor IDs or field tests before execution. -/
namespace PortGauge
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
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
open StencilShearScalar (Preserve Saved)
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
namespace Deck
variable {F P : Type} {u : Input F P} {t : Table} {d r : Nat} {x y z : Ctrl F P}
    {i j k n p : Nat} {ys : List Nat} {H : Nat→Bool} {rev : Bool} {s s₂ : Store F}
    {l : Nat} {a : Recipe .rect (2*l) (4*l+1)}

open PortChart.Replay (Untouched hop jumped hopRun)
open Seek (Query Ready Bank Cells)
variable {K A B J M N R E W : Nat} {q : Query P}

open Cache (upper lower Stored raw)
open PortChart.Exit (Books)
open PortChart.Exit.Reopen (tip)

def Addresses (M S : Nat) (x : Ctrl F P) : Nat→List Nat→Prop
  | _,[] => True
  | p,i::ys => x.index p=i ∧ x.index (p+1)=M+i ∧
      x.index (p+2)=lower S i ∧ x.index (p+3)=lower S i+1 ∧ Addresses M S x (p+4) ys

structure Geometry (N M A S : Nat) (x : Ctrl F P) (q : Query P) (ys : List Nat) (J : Nat) : Prop where
  low : M+N≤J
  high : J+7≤A
  pivot : x.index J=q.pivot
  target : x.index (J+1)=upper S q.pivot
  rev : x.index (J+2)=q.rev.toNat
  first : M+N≤x.index (J+3)
  last : x.index (J+3)+N≤A
  source : ∀i<N,x.index (x.index (J+3)+i)=(q.mask i).toNat
  start : M+N≤x.index (J+4)
  limit : x.index (J+5)≤A
  stop : x.index (J+5)=x.index (J+4)+4*ys.length
  cells : Addresses M S x (x.index (J+4)) ys
  scratch : x.index (J+6)=M

variable {S D : Nat} {f : Nat→ParityPrice.Lex P}

theorem Addresses.strip (a : Addresses M S x p ys)
    (m : ∀i∈ys,value y (lower S i)=f i)
    (fixed : ∀i,49≤i → y.index i=x.index i)
    (lo : 49≤p) : Strip M y f p ys := by
  induction ys generalizing p with
  | nil => trivial
  | cons i ys ih =>
    obtain ⟨label,mask,u,v,rest⟩ := a
    refine ⟨(fixed p lo).trans label,(fixed _ (by omega)).trans mask,?_,
      ih rest (fun _ h=>m _ (List.mem_cons_of_mem _ h)) (by omega)⟩
    rw [Seek.word,fixed (p+2) (by omega),fixed (p+3) (by omega),u,v]
    exact m _ List.mem_cons_self

theorem Geometry.activate (c : Geometry N M A S x q ys J) (space : 49≤M)
    (m : ∀i∈ys,value y (lower S i)=q.score i)
    (t : value y (upper S q.pivot)=q.target)
    (fixed : ∀i,49≤i → y.index i=x.index i) :
    Card N M A y q ys J := by
  have lo := c.low
  have a := c.first
  have b := c.start
  have cell := c.cells.strip m fixed (by omega)
  have e (n : Nat) := fixed (J+n) (by omega)
  refine ⟨lo,c.high,(e 0).trans c.pivot,?_,(e 2).trans c.rev,?_,?_,?_,?_,?_,?_,?_,(e 6).trans c.scratch⟩
  · rw [e 1,c.target];exact t
  · rw [e 3];exact a
  · rw [e 3];exact c.last
  · intro i hi;rw [e 3,fixed _ (by omega)];exact c.source _ hi
  · rw [e 4];exact b
  · rw [e 5];exact c.limit
  · rw [e 5,e 4];exact c.stop
  rw [e 4];exact cell

#print axioms Geometry.activate
end Deck
end PortGauge

