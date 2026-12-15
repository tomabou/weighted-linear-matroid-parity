import PortChartGaugeFaceLoop

/-! Overwriting the consumed pivot archive's two cursor words with the actual new-cut interval. No arbitrary address in the protected header changes. -/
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
namespace Form
variable {F P : Type} {u : Input F P} {t : Table} {d r : Nat} {x y z : Ctrl F P}
    {i j k n p : Nat} {ys : List Nat} {H : Nat→Bool} {rev : Bool} {s s₂ : Store F}
    {l : Nat} {a : Recipe .rect (2*l) (4*l+1)}

open PortChart.Replay (Untouched hop jumped hopRun)
open Seek (Query Ready Bank Cells)
variable {K A B J M N R E W : Nat} {q : Query P}

open Deck (Addresses Geometry)
open Cache (upper lower)
variable {S D L V U X T C : Nat} {rs cs xs : List Nat}

open Deck (key)
theorem Patch.saved (p : Patch x y U V) (old : Deck.Saved t u x J E)
    (lo : key t u.n+2≤U) : Deck.Saved t u y J E := by
  have h := Deck.floor t u.n
  exact ⟨(p.high h (by omega)).trans old.cursor,
    (p.high (by omega) (by omega)).trans old.stop⟩

theorem Patch.inputs (p : Patch x y U V) (old : Cache.Inputs x N S D J xs)
    (lo : 49≤U) : Cache.Inputs y N S D J xs := by
  exact ⟨⟨(p.low lo (by decide) (by decide)).trans old.regs.n,
    (p.low lo (by decide) (by decide)).trans old.regs.start,
    (p.low lo (by decide) (by decide)).trans old.regs.cache,
    (p.low lo (by decide) (by decide)).trans old.regs.last,
    (p.low lo (by decide) (by decide)).trans old.regs.zero⟩,
    (p.low lo (by decide) (by decide)).trans old.start,old.safe⟩

theorem Patch.gap (p : Patch x y U V) (g : Deck.Gap t u M A x)
    (lo : key t u.n≤U) : Deck.Gap t u M A y := by
  have := ceiling t
  have upper : header t+1<key t u.n := by rw [Deck.span];omega
  exact ⟨g.lo,g.hi,by rw [p.high (i:=header t+1) (by omega) (by omega)];exact g.top⟩

def anchor (t : Table) := block [.lit 27 (header t+8)] ;;ₚ hop 27 1 12 ;;ₚ write 26 1 ;;ₚ write 18 1
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P}

theorem anchorRun (sc : Scalars P) (t : Table)
    (size : x.index 1=physical u.n) (pos : x.index 26=J) (last : x.index 18=E) :
    ∃ y,Runs sc u (anchor t) x y (physical u.n*15+7) ∧
      Patch x y (key t u.n) (key t u.n+2) ∧ Deck.Saved t u y J E := by
  let m := setI x 27 (header t+8)
  have p : Runs sc u (block [.lit 27 (header t+8)]) x m 1 := straight sc u x _
  have f : Patch x m 0 0 := ⟨fun _ h _=>set_ne _ _ (by unfold fixed at h;omega),rfl,rfl,rfl⟩
  have a : m.index 1=physical u.n := size
  obtain ⟨n,q,g,c,_⟩ := hopped sc u m 27 1 12 (by decide) (by decide) (by decide) 0 0
  have cur : n.index 27=key t u.n := by rw [c,a,Deck.span];rfl
  have lo := Deck.floor t u.n
  obtain ⟨z,r,h,b,d,_⟩ := writeRun sc u 26 1 cur lo
  obtain ⟨y,t₁,l,_,e,k⟩ := writeRun sc u 18 1 b (by omega)
  have raw := (f.trans g).free (key t u.n) (key t u.n+2)
  exact ⟨y,(p.seq (q.seq (r.seq t₁))).mono (by rw [a];omega),
    raw.trans (h.append l (by omega) (by omega)),
    (k _ (by omega) (by omega)).trans (d.trans ((raw.low lo (by decide) (by decide)).trans pos)),
    e.trans ((h.low lo (by decide) (by decide)).trans ((raw.low lo (by decide) (by decide)).trans last))⟩

#print axioms anchorRun
end Form
end PortGauge

