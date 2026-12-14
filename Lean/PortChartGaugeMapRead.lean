import PortChartGaugeMapLoop

/-! Reloading the consumed paired-word interval from the two real replay sentinels, and the two raw axis spans from the persistent post-pivot header. -/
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
namespace Reroll
variable {F P : Type} {u : Input F P} {t : Table} {d r : Nat} {x y z : Ctrl F P}
    {i j k n p : Nat} {ys : List Nat} {H : Nat→Bool} {rev : Bool} {s s₂ : Store F}
    {l : Nat} {a : Recipe .rect (2*l) (4*l+1)}

open PortChart.Replay (Untouched hop jumped hopRun)
open Seek (Query Ready Bank Cells)
variable {K A B J M N R E W : Nat} {q : Query P}

open Deck (Addresses Geometry)
open Cache (upper lower)
variable {S D L V U X T C : Nat} {rs cs xs : List Nat}

variable {rmap cmap : Nat→Nat} {dest : Nat} {mat : Nat→Nat→F}

open PortSlotBijection (swap)
open StencilPivotQueue (Pairs words)
open Form (Patch Raw)
variable {us : Pairs} {Y Z : Nat}

open PortReplayRun (Spool)
open Deck (key)
abbrev Same (x y : Ctrl F P) := Untouched x y 11 35

theorem Same.link (a : Same x y) (b : Same y z) : Same x z :=
  ⟨fun _ h=>(b.same _ h).trans (a.same _ h),b.field.trans a.field,b.val.trans a.val,b.res.trans a.res⟩

variable [Field F]
theorem Same.live (h : Same x y) (b : Live t u s x) : Live t u s y := by
  have hd := ceiling t
  have bound := bounds b
  change header t+8≤key t u.n ∧ key t u.n≤x.index (header t+1) at bound
  refine StencilPivotWindow.keep b ?_ (fun i _=>congrFun h.field i)
  intro i k
  change i<7 ∨ i=9 ∨ header t≤i ∧ i<key t u.n ∨ x.index (header t+1)≤i at k
  exact h.same _ (by omega)

def recover (t : Table) :=
  block [.lit 12 (header t+9)] ;;ₚ hop 12 1 12 ;;ₚ block [.get 13 12,.get 12 13]
def takeWord (inc d : Nat) := Replay.many 35 inc ;;ₚ block [.get d 35]
def locateOps := takeWord 4 24 ;;ₚ takeWord 0 25 ;;ₚ takeWord 3 14 ;;ₚ takeWord 1 15 ;;ₚ takeWord 1 16
def locate (t : Table) := seek t ;;ₚ locateOps ;;ₚ hop 25 1 1

structure Pointers (x : Ctrl F P) (Z T X Y V : Nat) : Prop where
  maps : x.index (Z+4)=T
  labels : x.index (Z+7)=X
  middle : x.index (Z+8)=Y
  last : x.index (Z+9)=V

variable [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

theorem recoverRun (sc : Scalars P) (sp : Spool t u x us)
    (size : x.index 1=physical u.n) :
    ∃ y,Runs sc u (recover t) x y (physical u.n*15+5) ∧ Same x y ∧
      y.index 12=queueBase t u+3*us.length ∧ y.index 13=queueBase t u+5*us.length := by
  let m := setI x 12 (header t+9)
  have a : Runs sc u (block [.lit 12 (header t+9)]) x m 1 := straight sc u x _
  have d : m.index 1=physical u.n := size
  let z := jumped m 12 12 (m.index 1)
  have b : Runs sc u (hop 12 1 12) m z (m.index 1*15+2) :=
    hopRun sc u m _ _ _ (by decide) (by decide) (by decide)
  have low := Deck.floor t u.n
  have cur : z.index 12=key t u.n+1 := by
    unfold z jumped;rw [set_ne _ _ (by decide),set_eq,d,Deck.span]
    change header t+9+physical u.n*12=_;omega
  have hold (i : Nat) (hi : 35<i) : z.index i=x.index i := by
    unfold z jumped m;repeat rw [set_ne _ _ (by omega)]
  have lim : z.index (z.index 12)=queueBase t u+5*us.length := by
    rw [cur,hold _ (by omega),sp.stop]
  let y := after sc z [.get 13 12,.get 12 13]
  have g : Runs sc u (block [.get 13 12,.get 12 13]) z y 2 := straight sc u z _
  refine ⟨y,(a.seq (b.seq g)).mono (by rw [d];omega),⟨?_,rfl,rfl,rfl⟩,?_,lim⟩
  · intro i h
    simp only [y,after,act,z,jumped,m];repeat rw [set_ne _ _ (by omega)]
  have room : 35<queueBase t u+5*us.length := by
    have eq := archiveDir t u.n
    change archive t u.n=key t u.n+2 at eq
    unfold queueBase PortChart.flags;omega
  change (setI z 13 (z.index (z.index 12))).index (z.index (z.index 12))=_
  rw [lim,set_ne _ _ (by omega),hold _ room,sp.start]

#print axioms recoverRun
end Reroll
end PortGauge

