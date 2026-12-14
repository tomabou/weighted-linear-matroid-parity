import PortChartGaugeReindexGrid

/-! Reconstructing the logical dimension by a charged loop. Neither a low register surviving the pivot call nor a second input query is needed. -/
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

def args := block [.mov 0 1,.lit 1 0,.lit 8 0,.mov 9 2,.mov 21 26]
def advance := Replay.many 8 64 ;;ₚ block [.inc 1]
def setup := args ;;ₚ loop (.le 0 8) advance

structure Done (x y : Ctrl F P) (i : Nat) : Prop where
  high : ∀ k,22≤k → y.index k=x.index k
  field : y.field=x.field
  value : y.value=x.value
  result : y.result=x.result
  physical : y.index 0=x.index 1
  logical : y.index 1=i
  count : y.index 8=64*i
  base : y.index 9=x.index 2
  limit : y.index 21=x.index 26

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P}

theorem setupRun (sc : Scalars P) (u : Input F P)
    (size : x.index 1=physical u.n) :
    ∃ y,Runs sc u setup x y (u.n*67+6) ∧ Done x y u.n := by
  let v := after sc x [.mov 0 1,.lit 1 0,.lit 8 0,.mov 9 2,.mov 21 26]
  have p : Runs sc u args x v 5 := straight sc u x _
  have init : Done x v 0 := by
    refine ⟨?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    intro k hk;simp only [v,after,act];repeat rw [set_ne _ _ (by omega)]
  have next (i : Nat) (hi : i<u.n) (y : Ctrl F P) (d : Done x y i) :
      ¬test y (.le 0 8) ∧ ∃ z,Runs sc u advance y z 65 ∧ Done x z (i+1) := by
    let z := setI (setI y 8 (y.index 8+64)) 1 (y.index 1+1)
    have h : Runs sc u advance y z 65 := (Replay.manyRun _ _ _ _ _).seq (straight sc u _ [.inc 1])
    refine ⟨by rw [test,d.physical,size,d.count,physical];omega,z,h,?_,d.field,d.value,d.result,
      d.physical,congrArg (·+1) d.logical,?_,d.base,d.limit⟩
    · intro k hk;unfold z; rw [set_ne _ _ (by omega),set_ne _ _ (by omega),d.high _ hk]
    unfold z;rw [set_ne _ _ (by decide),set_eq,d.count];omega
  have stop (y : Ctrl F P) (d : Done x y u.n) : test y (.le 0 8) := by
    rw [test,d.physical,size,d.count,physical];omega
  obtain ⟨m,q,g⟩ := iterate (fun i y=>Done x y i) init next stop
  exact ⟨m,(p.seq q).mono (by omega),g⟩

omit [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem handoff (live : Live t u s x)
    (g : Grid s (physical u.n) rmap cmap x y (physical u.n)) (d : Done y z u.n)
    (right : ∀i<physical u.n,∀j<physical u.n,chart s (physical u.n) rmap cmap i j=mat i j) :
    StencilStartup.Chart t u.n (x.index 2) mat (tape z) := by
  obtain ⟨_,lo,room,dim,pos⟩ := dimensions live
  have dir : Deck.key t u.n≤x.index (header t+1) := (bounds live).2
  rw [Deck.span] at dir
  refine ⟨pos,d.physical.trans ((g.stable.regs _ (by unfold protectedAt;decide)).trans dim),
    d.logical,d.base.trans (g.stable.regs _ (by unfold protectedAt;decide)),d.limit.trans g.dest,
    by omega,?_,?_⟩
  · unfold physical at dir;omega
  intro i hi j hj
  exact (congrFun d.field _).trans ((g.data i hi j hj).trans (right _ hi _ hj))

#print axioms setupRun
#print axioms handoff
end Reroll
end PortGauge

