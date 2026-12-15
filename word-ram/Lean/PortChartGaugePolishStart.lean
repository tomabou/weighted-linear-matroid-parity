import PortChartGaugePolishLoop
import PortChartGaugeMapRoute

/-! Load either traversal interval through the high persistent control block. Only the two retired archive cursors and the scratch strip become volatile. -/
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
namespace Polish
variable {F P : Type} {u : Input F P} {t : Table} {d r : Nat} {x y z : Ctrl F P}
    {i j k n p : Nat} {ys : List Nat} {H : Nat→Bool} {rev : Bool} {s s₂ : Store F}
    {l : Nat} {a : Recipe .rect (2*l) (4*l+1)}

open PortChart.Replay (Untouched hop jumped hopRun)
open Seek (Query Ready Bank Cells)
variable {K A B J M N R E W : Nat} {q : Query P}


variable {S D L V U X T C : Nat} {rs cs xs : List Nat}

variable {rmap cmap : Nat→Nat} {dest : Nat} {mat : Nat→Nat→F}

open Deck (Gap Guard Anchor Saved Changes Still Focus Source Copy key steer steerFee)
open StencilGaugeLane (flags)
open ParityPeelPass (Gate Pivot useR useC coeffR coeffC)
open ParityInsertFlow (rows cols)
open FiveStoreBudget (tick)
open PortTwin (Cursor)
variable {g : Gate Nat} {gs : List (Gate Nat)} {col : Bool}

open Reroll (control seek seekFee seekRun controlFloor takeWord takeWordRun)

structure Fence (t : Table) (u : Input F P) (M A : Nat) (x y : Ctrl F P) : Prop where
  alloc : x.index (header t+1)≤y.index (header t+1)
  keep : ∀i,key t u.n+2≤i → i<A → i<M ∨ M+physical u.n≤i → y.index i=x.index i
  field : ∀ i,RollRoute.reserve t≤i → i<A → y.field i=x.field i
  value : y.value=x.value
  result : y.result=x.result

theorem fenced (h : Guard t u M A x y) : Fence t u M A x y :=
  ⟨h.alloc,fun i l=>h.keep i (by omega),h.field,h.value,h.result⟩

theorem Fence.still (g : Gap t u M A x) (a : Fence t u M A x y) :
    Still (M+physical u.n) A x y :=
  ⟨fun _ l h=>a.keep _ (by have := g.lo;omega) h (.inr l),a.value⟩

theorem Fence.gap (a : Fence t u M A x y) (g : Gap t u M A x) : Gap t u M A y :=
  ⟨g.lo,g.hi,Nat.le_trans g.top a.alloc⟩

theorem Fence.trans (a : Fence t u M A x y) (b : Fence t u M A y z) : Fence t u M A x z :=
  ⟨Nat.le_trans a.alloc b.alloc,fun _ lo hi f=>(b.keep _ lo hi f).trans (a.keep _ lo hi f),
    fun _ lo hi=>(b.field _ lo hi).trans (a.field _ lo hi),
    b.value.trans a.value,b.result.trans a.result⟩

def beginAt (t : Table) (o : Nat) :=
  ((seek t ;;ₚ takeWord o 26) ;;ₚ takeWord 1 18) ;;ₚ (Form.anchor t ;;ₚ steer t)
def startFee (n : Nat) := Reroll.seekFee n+4+(physical n*15+7+steerFee (physical n))

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P}

theorem beginRun (sc : Scalars P) (o : Nat) (off : o≤1)
    (gap : Gap t u M A x) (live : Live t u s x)
    (start : x.index (control t u.n+o)=J) (stop : x.index (control t u.n+o+1)=E) :
    ∃ y,Runs sc u (beginAt t o) x y (startFee u.n) ∧
      Fence t u M A x y ∧ Cursor t u s M A J E y := by
  obtain ⟨v,p,f,ptr,_⟩ := seekRun sc t u live.live.factors.dim
  have lo := controlFloor t u.n
  obtain ⟨w,q,g,mid,l,_⟩ := takeWordRun sc u 26 o (by decide) ptr lo
  obtain ⟨n,r,b,_,e,k⟩ := takeWordRun sc u 18 1 (by decide) mid (by omega)
  have l₁ : n.index 26=J := by rw [k _ (by decide) (by decide),l,f.same _ (by omega),start]
  have e₁ : n.index 18=E := by rw [e,g.same _ (by omega),f.same _ (by omega),stop]
  have raw := Reroll.Same.link f (g.link b)
  have first : Guard t u M A x n := (Deck.spare
    ⟨fun _ a=>raw.same _ (by omega),raw.field,raw.val,raw.res⟩).guard gap
  have ready := first.gap gap
  obtain ⟨z,body,h,saved⟩ := Form.anchorRun (u:=u) sc t (raw.same _ (by decide) |>.trans live.live.factors.dim) l₁ e₁
  have floor := Deck.floor t u.n
  have base := ceiling t
  have side := Deck.span t u.n
  have seam : Fence t u M A n z := ⟨Nat.le_of_eq (h.high (by omega) (by omega)).symm,
    fun _ a _ _=>h.high (by omega) (by omega),fun i _ _=>congrFun h.field i,h.val,h.result⟩
  have live' := h.live (raw.live live) (Nat.le_refl _)
    (by have := ready.lo;have := ready.hi;have := ready.top;omega)
  obtain ⟨y,run,last,post⟩ := PortTwin.loadCursor sc (seam.gap ready) live' saved
  exact ⟨y,(((p.seq q).seq r).seq (body.seq run)).mono (by unfold startFee;omega),
    ((fenced first).trans seam).trans (fenced last),post⟩

#print axioms beginRun
end Polish
end PortGauge
