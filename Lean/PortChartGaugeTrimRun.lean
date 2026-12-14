import PortChartGaugeTrimMark

/-! Full physical dead-slot clipping with unchanged signs, canonical matrix, and position markers. At most one quadratic pass even when no masks are touched. -/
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

def cmd (t : Table) := mark t ;;ₚ block [.mov 35 21] ;;ₚ all
def bill (n k l : Nat) := markFee n k+(1+fee (physical n) l)

structure Edited (x y : Ctrl F P) (M N R A : Nat) : Prop where
  history : ∃v z,Same x v ∧ Patch v z M (M+N) ∧ Patch z y R A

theorem Edited.keep (q : Edited x y M N R A)
    (i : Nat) (lo : 49≤i) (s : i<M ∨ M+N≤i) (sep : i<R ∨ A≤i) : y.index i=x.index i := by
  obtain ⟨_,_,f,g,h⟩ := q.history
  exact (h.high lo sep).trans ((g.high lo s).trans (f.same _ (by omega)))

theorem Edited.value (q : Edited x y M N R A) : y.value=x.value := by
  obtain ⟨_,_,f,g,h⟩ := q.history
  exact h.val.trans (g.val.trans f.val)

theorem Edited.result (q : Edited x y M N R A) : y.result=x.result := by
  obtain ⟨_,_,f,g,h⟩ := q.history
  exact h.result.trans (g.result.trans f.res)

theorem Edited.field (q : Edited x y M N R A) : y.field=x.field := by
  obtain ⟨_,_,f,g,h⟩ := q.history
  exact h.field.trans (g.field.trans f.field)

theorem quadratic (hn : 0<physical n) (k : i≤physical n) (l : j≤physical n) :
    bill n i j≤140*physical n*physical n := by
  have lo := Nat.le_mul_of_pos_right (physical n) hn
  have one := Nat.mul_le_mul_left (physical n) (show Reroll.cellCost i 0+2≤17*physical n by
    unfold Reroll.cellCost;omega)
  have three := Nat.mul_le_mul l (show laneFee (physical n)+2 ≤ 28*physical n by unfold laneFee;omega)
  rw [Nat.mul_left_comm (physical n) 17] at one
  rw [Nat.mul_left_comm (physical n) 28] at three
  unfold bill markFee Reroll.sweepFee decodeFee Reroll.seekFee fee
  rw [Nat.mul_assoc 140];omega

variable [Field F]

theorem Edited.live (q : Edited x y M (physical u.n) R A)
    (b : Live t u s x) (k : key t u.n≤M) (m : M+physical u.n≤R) (l : R≤A)
    (a : A≤x.index (header t+1)) : Live t u s y := by
  obtain ⟨_,_,f,g,h⟩ := q.history
  have hi := ceiling t
  have low := Deck.span t u.n
  have upper := f.same (header t+1) (by omega)
  refine h.live (g.live (f.live b) k (by omega)) (by omega) ?_
  rw [g.high (i:=header t+1) (by omega) (by omega),upper]
  exact a

variable [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

theorem run (sc : Scalars P) (u : Input F P)
    (dim : x.index 1=physical u.n) (a : Item x (control t u.n) J E B M T C L X Y V D S U)
    (lo : 49≤M) (hi : M+physical u.n≤B) (atEnd : E=B+7*ks.length)
    (front : E≤X) (last : V=X+ys.length) (after : V≤R)
    (raw : Raw x X ys) (masks : stripes x (physical u.n) fs B R ks) :
    ∃ y,Runs sc u (cmd t) x y (bill u.n ys.length ks.length) ∧
      Edited x y M (physical u.n) R (R+physical u.n*ks.length) ∧
      stripes y (physical u.n) (fun k=>trim ys (fs k)) B R ks := by
  obtain ⟨z,p,⟨v,f,g⟩,tab,n,c,d,e⟩ := markRun sc u dim a lo (by omega) last raw
  let w := setI z 35 (z.index 21)
  have start : Runs sc u (block [.mov 35 21]) z w 1 := straight sc u z _
  have keep (i : Nat) (low : 49≤i) (high : M+physical u.n≤i) : w.index i=x.index i := by
    unfold w;rw [set_ne _ _ (by omega),g.high low (by omega),f.same _ (by omega)]
  have raw' := masks.keep (y:=w) (fun i b=>keep _ (by omega) (by omega))
  have h : Patch z w R (R+physical u.n*ks.length) :=
    ⟨fun _ a _=>set_ne _ _ (by unfold Form.fixed at a;omega),rfl,rfl,rfl⟩
  have table : slots w M (physical u.n) ys := by
    intro i k
    unfold w;rw [set_ne _ _ (by omega),tab _ k]
  obtain ⟨y,q,paid,result⟩ := allRun sc u table n d (e.trans atEnd) c lo hi (by omega) raw'
  exact ⟨y,p.seq (start.seq q),⟨⟨v,z,f,g,h.trans paid⟩⟩,result⟩

#print axioms quadratic
#print axioms run
end Trim
end PortGauge
