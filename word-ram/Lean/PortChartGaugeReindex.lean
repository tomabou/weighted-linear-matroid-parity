import PortChartGaugeReindexHeader

/-! Canonical fresh chart from a routed live buffered chart, with exact frame, initialized empty directory and a table-dependent explicit quadratic-times-width budget. One charged call per augmentation, never per contact. -/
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

def cmd (t : Table) := grid t ;;ₚ setup ;;ₚ lift (StencilStartup.cmd t)
def cost (t : Table) (n : Nat) :=
  (StencilPivotBuild.price t+516)*(physical n*(physical n*width n))

theorem bound (t : Table) (hn : 0<n) :
    gridFee t (physical n) (width n)+(n*67+6+StencilStartup.fee n)≤cost t n := by
  have pos : 0<physical n := by unfold physical;omega
  have hw := FiveBound.width_pos hn
  have g := gridBound t pos hw
  have d := Nat.le_mul_of_pos_right (physical n) pos
  have e := Nat.mul_le_mul_left (physical n) (Nat.le_mul_of_pos_right (physical n) hw)
  have a : n*67+6≤4*physical n := by unfold physical;omega
  have f : StencilStartup.fee n=512*(physical n*physical n) := by rw [StencilStartup.fee,Nat.pow_two];rfl
  rw [f,cost,Nat.add_mul]
  omega

variable [Field F]

structure Rebuilt (t : Table) (u : Input F P) (x y : Ctrl F P) (mat : Nat→Nat→F) : Prop where
  live : Live t u (FiveStore.initial mat) y
  base : y.index (header t+1)=x.index 2
  grown : x.index (header t+1)+physical u.n*physical u.n≤y.index (header t+1)
  keep : ∀i,Deck.key t u.n≤i → i<y.index (header t+1) → y.index i=x.index i
  field : ∀i,3≤i → i<x.index 2 → y.field i=x.field i
  value : y.value=x.value
  result : y.result=x.result

theorem Rebuilt.guard (r : Rebuilt t u x y mat) (hi : A≤x.index (header t+1)) :
    Deck.Guard t u M A x y := by
  have lo := StencilBufferIO.floor t
  have a := r.base
  have b := r.grown
  exact ⟨by omega,fun _ h f _=>r.keep _ (by omega) (by omega),
    fun _ m n=>r.field _ (by omega) (by omega),r.value,r.result⟩

variable [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

theorem run (sc : Scalars P) (b : Live t u s x) (maps : Maps x (physical u.n) rmap cmap)
    (right : ∀i<physical u.n,∀j<physical u.n,chart s (physical u.n) rmap cmap i j=mat i j) :
    ∃ y,Runs sc u (cmd t) x y (cost t u.n) ∧ Rebuilt t u x y mat := by
  obtain ⟨_,_,room,dim,hn⟩ := dimensions b
  obtain ⟨m,z,g⟩ := gridRun sc b maps
  obtain ⟨v,p,d⟩ := setupRun sc u ((g.stable.regs _ (by unfold protectedAt;decide)).trans dim)
  obtain ⟨o,q,out⟩ := StencilInit.run (handoff b g d right)
  let y := pack v o v.pc
  have done : Runs sc u (lift (StencilStartup.cmd t)) v y (StencilStartup.fee u.n) := liftRun sc u q
  have h : y.index (header t+1)=x.index 2 := out.base
  refine ⟨y,(z.seq (p.seq done)).mono (bound t hn),
    ⟨out.live,out.indexed,out.ptr,FiveBound.width_pos hn⟩,h,by rw [h];exact room,?_,?_,
    d.value.trans g.stable.value,d.result.trans g.stable.result⟩
  · intro i lo hi
    have floor := Deck.floor t u.n
    exact (out.free _ lo (by omega)).trans ((d.high i (by omega)).trans
      (g.stable.regs i (by unfold protectedAt;omega)))
  intro i lo hi
  exact (out.mem _ (by omega) (by omega)).trans ((congrFun d.field i).trans (g.stable.field _ lo (.inl hi)))

#print axioms bound
#print axioms run
end Reroll
end PortGauge

