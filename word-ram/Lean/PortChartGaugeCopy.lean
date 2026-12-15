import PortChartGaugeStamp

/-! Measured WHILE mask copy; the zero- and one-orientation choices share the same executable code. -/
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
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P}

theorem stampRun (sc : Scalars P) (u : Input F P) (h : Source M N R H rev x)
    (j : i<N) (c : Copy M N R H rev x y i) :
    ∃ z, Runs sc u stamp y z 9 ∧ Copy M N R H rev x z (i+1) := by
  have lo := h.safe
  have hi := h.apart
  have input : y.index (y.index 37)=(H i).toNat := by
    rw [c.src,c.patch.keep _ (by omega) (by omega),h.data _ j]
  have mode := (c.patch.keep 28 (by omega) (by omega)).trans h.mode
  have p := pickBit sc u y (H i) rev input mode
  let v := setI (setI y 43 (H i).toNat) 44 (flags H rev i).toNat
  have a : Runs sc u (fetch ;;ₚ xor) y v 5 := by
    unfold v StencilGaugeLane.flags
    cases rev <;> exact p
  let z := after sc v [.save 38 44,.inc 37,.inc 38,.inc 39]
  have w : Runs sc u output v z 4 := straight sc u v _
  have data : v.index 38=M+i := c.dst
  have same (k : Nat) (side : k<37 ∨ 44<k) (ne : k≠M+i) : z.index k=y.index k := by
    simp only [z,after,act,data]
    repeat rw [set_ne _ _ (by omega)]
  refine ⟨z,a.seq w,⟨?_,c.patch.mem,c.patch.value,c.patch.result⟩,?_,?_,?_,?_⟩
  · intro k g f
    exact (same k g (by omega)).trans (c.patch.keep _ g f)
  · have src : v.index 37=R+i := c.src
    simp [z,after,act,setI,put,data,src,show 37≠M+i by omega];omega
  · simp [z,after,act,setI,put,data,show 38≠M+i by omega];omega
  · have count : v.index 39=i := c.count
    simp [z,after,act,setI,put,data,count,show 39≠M+i by omega]
  intro k hk
  by_cases e : k=i
  · subst k
    have bit : v.index 44=(flags H rev i).toNat := set_eq _ _ _
    simp [z,after,act,setI,put,data,bit,show M+i≠39 by omega,show M+i≠38 by omega,show M+i≠37 by omega]
  exact (same _ (by omega) (by omega)).trans (c.data k (by omega))

theorem copyRun (sc : Scalars P) (u : Input F P) (h : Source M N R H rev x) :
    ∃ y, Runs sc u copy x y (N*11+1) ∧ Copy M N R H rev x y N := by
  have dim {y : Ctrl F P} {i : Nat} (p : Copy M N R H rev x y i) : y.index 1=N :=
    (p.patch.keep _ (by decide) (.inl (Nat.lt_of_lt_of_le (by decide) h.safe))).trans h.dim
  apply iterate (n:=N) (k:=9) (d:=.le 1 39) (body:=stamp)
    (fun i y=>Copy M N R H rev x y i)
  · exact ⟨Patch.refl _,h.first,h.left,h.zero,fun j m=>False.elim (by omega)⟩
  · intro i hi y step
    exact ⟨by rw [test,dim step,step.count];omega,stampRun sc u h hi step⟩
  intro y stop
  rw [test,dim stop,stop.count];omega

#print axioms copyRun
end Deck
end PortGauge

