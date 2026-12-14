import PortChartGaugeGrip

/-! After every dispatch or rebuild, recompute K by a charged unary multiply-add from the restored physical dimension. This deliberately assumes no volatile low register survives a dispatch. -/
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

structure Anchor (t : Table) (u : Input F P) (x : Ctrl F P) (J E : Nat) : Prop where
  index : x.index 40=key t u.n
  cursor : x.index 41=J
  stop : x.index 42=E

structure Saved (t : Table) (u : Input F P) (x : Ctrl F P) (J E : Nat) : Prop where
  cursor : x.index (key t u.n)=J
  stop : x.index (key t u.n+1)=E

theorem Saved.move (a : Saved t u x J E) (g : Gap t u M A x) (w : Guard t u M A x y)
    (e : y.index (key t u.n)=x.index (key t u.n)) : Saved t u y J E := by
  have lo := g.lo
  have hi := g.hi
  exact ⟨e.trans a.cursor,(w.keep _ (Nat.le_refl _) (by omega) (.inl (by omega))).trans a.stop⟩

theorem spare (h : Untouched x y 11 44) : Changes t u M x y :=
  ⟨fun _ l _ _=>h.same _ (by omega),h.field,h.val,h.res⟩

theorem sameKey (h : Untouched x y 11 44) :
    y.index (key t n)=x.index (key t n) := h.same _ (.inr (Nat.lt_of_lt_of_le (by decide) (floor t n)))

def stepOps : List Atom := [.get 41 40,.inc 40,.get 42 40,.dec 40]
def steer (t : Table) := (block [.lit 40 (header t+8)] ;;ₚ hop 40 1 12) ;;ₚ block stepOps
def steerFee (N : Nat) := N*15+7
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P}

theorem steerRun (sc : Scalars P) (h : Saved t u x J E) (dim : x.index 1=physical u.n) :
    ∃ y, Runs sc u (steer t) x y (steerFee (physical u.n)) ∧
      Untouched x y 11 44 ∧ Anchor t u y J E := by
  let start := setI x 40 (header t+8)
  have p : Runs sc u (block [.lit 40 (header t+8)]) x start 1 := straight sc u x _
  have m := hopRun sc u start 40 1 12 (by decide) (by decide) (by decide)
  have eq : start.index 1=physical u.n := dim
  rw [eq] at m
  let v := jumped start 40 12 (physical u.n)
  have anchor : v.index 40=key t u.n := by
    rw [span]
    simp [v,jumped,start,setI,put]
  have low := floor t u.n
  have c : v.index (key t u.n)=J := by
    simp [v,jumped,start,setI,put,show key t u.n≠11 by omega,show key t u.n≠40 by omega,h.cursor]
  have endAt : v.index (key t u.n+1)=E := by
    simp [v,jumped,start,setI,put,show key t u.n+1≠11 by omega,show key t u.n+1≠40 by omega,h.stop]
  let y := after sc v stepOps
  have z : Runs sc u (block stepOps) v y 4 := straight sc u v _
  refine ⟨y,((p.seq m).seq z).mono (by unfold steerFee;omega),⟨?_,rfl,rfl,rfl⟩,?_,?_,?_⟩
  · intro i hi
    simp only [y,stepOps,after,act,v,jumped,start]
    repeat rw [set_ne _ _ (by omega)]
  · simp [y,stepOps,after,act,setI,put,anchor]
  · simp [y,stepOps,after,act,setI,put,anchor,c]
  simp [y,stepOps,after,act,setI,put,anchor,
    show key t u.n+1≠40 by omega,show key t u.n+1≠41 by omega,endAt]

#print axioms steerRun
end Deck
end PortGauge

