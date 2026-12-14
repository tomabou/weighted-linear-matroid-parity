import PortChartGaugeDecode

/-! Mark all live axes once from the literal ordered labels. The Cartesian N by axes scan uses the existing slot-map sweep with an empty archive, not an uncharged membership oracle. -/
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

structure Mark (x : Ctrl F P) (M B E X V : Nat) : Prop where
  mask : x.index 24=M
  base : x.index 21=B
  stop : x.index 18=E
  first : x.index 14=X
  last : x.index 15=V
  zero : x.index 12=49
  zero' : x.index 13=49

def prepare := block [.mov 14 19,.mov 24 22,.lit 12 49,.lit 13 49]
def mark (t : Table) := (decode t ;;ₚ prepare) ;;ₚ Reroll.sweep true
def markFee (n k : Nat) := decodeFee n+4+Reroll.sweepFee (physical n) k 0

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P}

theorem prepareRun (sc : Scalars P) (u : Input F P)
    (g : Decoded x Z J E B M T C L X Y V D S U) :
    ∃ y,Runs sc u prepare x y 4 ∧ Same x y ∧ Mark y M B E X V := by
  let y := after sc x [.mov 14 19,.mov 24 22,.lit 12 49,.lit 13 49]
  refine ⟨y,straight sc u x _,⟨?_,rfl,rfl,rfl⟩,g.mask,g.old,g.stop,g.labels,g.endLabels,rfl,rfl⟩
  intro i h
  simp only [y,after,act];repeat rw [set_ne _ _ (by omega)]

theorem markRun (sc : Scalars P) (u : Input F P)
    (dim : x.index 1=physical u.n) (a : Item x (control t u.n) J E B M T C L X Y V D S U)
    (lo : 49≤M) (hi : M+physical u.n≤X) (last : V=X+ys.length) (raw : Raw x X ys) :
    ∃ y,Runs sc u (mark t) x y (markFee u.n ys.length) ∧
      (∃ v,Same x v ∧ Patch v y M (M+physical u.n)) ∧
      slots y M (physical u.n) ys ∧ y.index 1=physical u.n ∧
      y.index 24=M ∧ y.index 21=B ∧ y.index 18=E := by
  obtain ⟨w,p,h,f⟩ := decodeRun sc t u dim a
  obtain ⟨v,q,g,m⟩ := prepareRun sc u f
  have s := h.link g
  have arg : Reroll.Source v true (physical u.n) 49 X ys [] :=
    ⟨(s.same _ (by decide)).trans dim,m.zero,m.zero',m.first,m.last.trans last,Nat.le_refl _,
      by omega,Reroll.hand s raw (by omega),trivial⟩
  obtain ⟨y,r,k,d⟩ := Reroll.sweepRun sc u arg m.mask (by simpa using lo) hi
  exact ⟨y,(p.seq q).seq r,⟨v,s,k⟩,d,(k.low lo (by decide) (by decide)).trans arg.dim,
    (k.low lo (by decide) (by decide)).trans m.mask,(k.low lo (by decide) (by decide)).trans m.base,
    (k.low lo (by decide) (by decide)).trans m.stop⟩

#print axioms markRun
end Trim
end PortGauge
