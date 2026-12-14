import PortChartGaugeLoad
import PortChartGaugeCopy

/-! Register hand-off for the entire search/edit segment. All candidate addresses, scores and the caller's physical mask are retrieved by the compiled code from the seven-word card. -/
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

def prepare := load ;;ₚ copy
def prepFee (N : Nat) := N*11+21

theorem Card.sourceOf (c : Card (physical u.n) M A x q ys J) (f : Focus x J)
    (lo : 49≤M) (dim : x.index 1=physical u.n) :
    Source M (physical u.n) (x.index (J+3)) q.mask q.rev x :=
  ⟨lo,c.first,dim,f.mode.trans c.rev,f.src,f.left.trans c.scratch,f.count,c.source⟩

theorem Card.ready (c : Card (physical u.n) M A x q ys J) (f : Focus x J) (lo : 49≤M)
    (d : Copy M (physical u.n) (x.index (J+3)) q.mask q.rev x y (physical u.n)) :
    Ready u q y ys := by
  have st : Still (M+physical u.n) A x y :=
    ⟨fun _ l _=>d.patch.keep _ (by omega) (.inr l),d.patch.value⟩
  have unchanged (i : Nat) (hi : i<37) : y.index i=x.index i :=
    d.patch.keep _ (.inl hi) (.inl (by omega))
  have endAt := c.start
  have pos := (unchanged 30 (by decide)).trans f.start
  have ptr := (unchanged 27 (by decide)).trans (f.mask.trans c.scratch)
  refine ⟨⟨(unchanged 24 (by decide)).trans (f.tip.trans c.pivot),?_,by omega,
    ⟨?_,?_⟩,(unchanged 28 (by decide)).trans (f.mode.trans c.rev),
    (unchanged 29 (by decide)).trans f.zero⟩,by omega,?_,?_⟩
  · rw [←c.target]
    simp only [PriceBank.read,ptrs,Adr.atReg,value,d.patch.value,unchanged 25 (by decide),
      unchanged 26 (by decide),f.main,f.aux]
  · change 27≤y.index 27;omega
  · intro i hi
    change y.index (y.index 27+i)=_
    rw [ptr];exact d.data _ hi
  · rw [unchanged 36 (by decide),f.stop,c.stop,pos]
  rw [pos]
  exact (c.cells.keep st c.start (c.stop ▸ c.limit)).cells ptr

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P}

theorem prepareRun (sc : Scalars P) (g : Gap t u M A x) (b : Live t u s x)
    (a : Anchor t u x J E) (c : Card (physical u.n) M A x q ys J) :
    ∃ y, Runs sc u prepare x y (prepFee (physical u.n)) ∧
      Changes t u M x y ∧ y.index (key t u.n)=J+7 ∧ Ready u q y ys := by
  have lo := g.low
  have space := g.lo
  obtain ⟨m,p,w,advanced,f⟩ := loadRun sc a (by have := c.low;omega) M
  have now := c.keep ((w.guard g).still g)
  have dim : m.index 1=physical u.n := (w.buffer g b).live.factors.dim
  obtain ⟨y,z,d⟩ := copyRun sc u (now.sourceOf f lo dim)
  refine ⟨y,(p.seq z).mono (by unfold prepFee;omega),w.trans d.patch.changes,
    ?_,now.ready f lo d⟩
  have low := floor t u.n
  rw [d.patch.keep _ (by omega) (by omega),advanced]

#print axioms prepareRun
end Deck
end PortGauge

