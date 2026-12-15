import PortChartGaugeMapSource
import PortChartAmbientReplay

/-! A fresh zero-padded canonical pivot chart from only live memory, the retained physical archive and post-pivot axis labels. Includes inactive labels, field stability, and a charged map recovery. -/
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

open PortChart.Exit (Annotated rack rackRows rackCols pivotPositions)
open PortChart.SlotReplay (view)
open PortSlotBijection (slot)
open ForestLine.Executable (Proposal)
open StencilClipSpec (agrees)
open ParityPeelMixed (pad)
open PortPivotSeries (ambient Legal)
open StencilPivotQueue (Pairs)
variable {Q : Type} {G : ParityBR.Graph Nat} {R Z : List Nat}
    {S₀ : Labels} {b : Proposal F Q} {xs₀ : Pairs}

open PortChart.Exit (rackAxes)
open PortReplayRun (Spool)
open Deck (key)
variable {Y : Nat} {v : Ctrl F P}

def reboot (t : Table) := makeMaps t ;;ₚ cmd t
def amount (t : Table) (n : Nat) := 61*physical n*physical n+cost t n

variable [Field F]

structure Routed (t : Table) (u : Input F P) (x y : Ctrl F P) (mat : Nat→Nat→F) (T : Nat) : Prop where
  live : Live t u (FiveStore.initial mat) y
  base : y.index (header t+1)=x.index 2
  grown : x.index (header t+1)+physical u.n*physical u.n≤y.index (header t+1)
  keep : ∀i,key t u.n≤i → i<y.index (header t+1) → i<T ∨ T+2*physical u.n≤i → y.index i=x.index i
  field : ∀i,3≤i → i<x.index 2 → y.field i=x.field i
  value : y.value=x.value
  result : y.result=x.result

theorem Routed.from (a : Supply t u x rs cs T X Y V)
    (h : Same x z) (p : Form.Patch z v T (T+2*physical u.n))
    (r : Rebuilt t u v y mat) : Routed t u x y mat T := by
  have high := a.lower
  have floor := Deck.floor t u.n
  have hi := ceiling t
  have gap := a.gap
  have c := controlFloor t u.n
  have d : v.index 2=x.index 2 :=
    (p.low (by omega) (by decide) (by decide)).trans (h.same _ (by decide))
  have l : header t+1<T := by rw [controlEq] at high;omega
  have b : v.index (header t+1)=x.index (header t+1) :=
    (p.high (by omega) (by omega)).trans (h.same _ (by omega))
  exact ⟨r.live,r.base.trans d,by rw [←b];exact r.grown,
    fun _ lo hi sep=>(r.keep _ lo hi).trans ((p.high (by omega) sep).trans (h.same _ (by omega))),
    fun i lo hi=>(r.field _ lo (by rw [d];exact hi)).trans (congrFun (p.field.trans h.field) i),
    r.value.trans (p.val.trans h.val),r.result.trans (p.result.trans h.res)⟩

theorem sentinel (good : Legal N mat xs₀) : swaps xs₀ N=N := by
  induction xs₀ generalizing mat with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨d,r⟩ := p
    have a := good.1
    have b := good.2.1
    rw [swaps,PortSlotBijection.swap,ite_eq_right (by omega : N≠d),ite_eq_right (by omega : N≠r)]
    exact ih good.2.2.2

variable [DecidableEq F] [IntModule Q] [LE Q] [LT Q]

theorem routedEq (a : Annotated b G)
    (rp : (xs₀.map Prod.fst).Perm (b.X++b.C)) (cp : (xs₀.map Prod.snd).Perm (b.Y++b.T))
    (good : Legal N mat xs₀) (ys : List Nat) :
    routed N ys xs₀=restrict N ys (pivotPositions b xs₀) := by
  funext i
  by_cases h : i∈ys
  · rw [routed,restrict,ite_eq_left h,ite_eq_left h,actualSlot a rp cp]
  rw [routed,restrict,ite_eq_right h,ite_eq_right h,sentinel good]

theorem axisLimit (a : Annotated b G)
    (room : ∀i∈b.src++(b.beforeCols++b.T),i<N) :
    (rack b).rows.length+(rack b).cols.length≤N := by
  have sub : (rack b).axes⊆List.range N :=
    fun _ m=>List.mem_range.mpr (room _ (a.carryOver ((rackAxes b).subset m)))
  have nd := (rackAxes b).nodup_iff.mpr a.postNd
  by_cases ok : (rack b).axes.length≤N
  · rw [←List.length_append];exact ok
  have big := (ParityAcyclic.full nd sub (by rw [List.length_range];omega)).length_eq
  rw [List.length_range] at big
  rw [←List.length_append];exact Nat.le_of_eq big.symm

variable [IntModule P] [LE P] [DecidableLE P]

theorem routeRun (sc : Scalars P) (legal : u.Legal) (a : Annotated b G)
    (room : ∀i∈b.src++(b.beforeCols++b.T),i<physical u.n)
    (installed : agrees (b.installed b.matching) mat b.src (b.beforeCols++b.T))
    (rp : (xs₀.map Prod.fst).Perm (b.X++b.C)) (cp : (xs₀.map Prod.snd).Perm (b.Y++b.T))
    (good : Legal (physical u.n) mat xs₀) (dense : eval s=ambient mat xs₀)
    (live : Live t u s x) (sp : Spool t u x xs₀)
    (r : Supply t u x (rack b).rows (rack b).cols T X Y V) :
    ∃ y,Runs sc u (reboot t) x y (amount t u.n) ∧ Routed t u x y (pad b.rows b.cols b.pivot) T := by
  obtain ⟨m,p,⟨z,f,g⟩,maps⟩ := makeMapsRun sc legal sp live.live.factors.dim r (axisLimit a room)
  rw [routedEq a rp cp good,routedEq a rp cp good] at maps
  have low := r.lower
  have mid := r.middle
  have hi := r.upper
  have lim := r.limit
  have gap := r.gap
  have hd := ceiling t
  have top : z.index (header t+1)=x.index (header t+1) := f.same _ (by omega)
  unfold control at low
  have live' := g.live (f.live live) (by omega) (by omega)
  obtain ⟨y,q,d⟩ := pivotRun sc a room installed rp cp good dense live' maps
  exact ⟨y,p.seq q,Routed.from r f g d⟩

#print axioms routeRun
end Reroll
end PortGauge

