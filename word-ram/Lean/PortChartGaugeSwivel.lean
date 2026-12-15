import PortChartGaugeSwap

/-! Operational recovery of a label's current slot from the actual archived pair stream. Inactive labels stay at the out-of-range sentinel, even when a label value coincides with a pivot word. -/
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

abbrev Quiet (x y : Ctrl F P) := Untouched x y 29 33

theorem Quiet.link (a : Quiet x y) (b : Quiet y z) : Quiet x z :=
  ⟨fun _ h=>(b.same _ h).trans (a.same _ h),b.field.trans a.field,b.val.trans a.val,b.res.trans a.res⟩

theorem Quiet.patch (a : Quiet x y) (X Y : Nat) : Patch x y X Y :=
  ⟨fun _ h _=>a.same _ (by unfold Form.fixed at h;omega),a.field,a.val,a.res⟩

theorem Quiet.words (a : Quiet x y) (l : 49≤X) (c : words (tape x) X us) :
    words (tape y) X us :=
  StencilPivotQueue.copy c (fun _ lo _=>a.same _ (by omega))

def takeRight := block [.mov 31 33]
def takeLeft := block [.mov 31 32]
def turn := equal 31 32 takeRight (equal 31 33 takeLeft skip)
def draw := block [.get 32 29,.inc 29,.get 33 29,.inc 29]
def swivel := draw ;;ₚ turn
def turnAll := loop (.le 13 29) swivel

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P}

theorem turnRun (sc : Scalars P) (u : Input F P) (x : Ctrl F P) :
    ∃ y,Runs sc u turn x y 7 ∧ Quiet x y ∧
      y.index 29=x.index 29 ∧ y.index 31=swap (x.index 32) (x.index 33) (x.index 31) := by
  have f (k : Nat) : Quiet x (setI x 31 k) :=
    ⟨fun _ h=>set_ne _ _ (by omega),rfl,rfl,rfl⟩
  by_cases h : x.index 31=x.index 32
  · have p := Runs.eq (i:=31) (j:=32) h (straight sc u x [.mov 31 33]) (equal 31 33 takeLeft skip)
    exact ⟨_,p.mono (by decide),f _,rfl,by rw [swap,ite_eq_left h];rfl⟩
  by_cases g : x.index 31=x.index 33
  · have p := Runs.eq (i:=31) (j:=33) g (straight sc u x [.mov 31 32]) skip
    exact ⟨_,(Runs.ne h p takeRight).mono (by decide),f _,rfl,by rw [swap,ite_eq_right h,ite_eq_left g];rfl⟩
  have p := Runs.ne (i:=31) (j:=33) g (Runs.skip sc u x) takeLeft
  exact ⟨_,(Runs.ne h p takeRight).mono (by decide),Untouched.refl _ _ _,rfl,
    by rw [swap,ite_eq_right h,ite_eq_right g]⟩

theorem swivelRun (sc : Scalars P) (u : Input F P)
    (cur : x.index 29=X) (lo : 49≤X)
    (row : x.index X=d) (col : x.index (X+1)=r) :
    ∃ y,Runs sc u swivel x y 11 ∧ Quiet x y ∧
      y.index 29=X+2 ∧ y.index 31=swap d r (x.index 31) := by
  let m := after sc x [.get 32 29,.inc 29,.get 33 29,.inc 29]
  have p : Runs sc u draw x m 4 := straight sc u x _
  have f : Quiet x m := by
    refine ⟨?_,rfl,rfl,rfl⟩;intro i h
    simp only [m,after,act];repeat rw [set_ne _ _ (by omega)]
  obtain ⟨y,q,g,v,a⟩ := turnRun sc u m
  have md : m.index 32=d := by change x.index (x.index 29)=_;rw [cur,row]
  have mr : m.index 33=r := by
    simp [m,after,act,setI,put,cur,show X+1≠29 by omega,show X+1≠32 by omega,col]
  exact ⟨y,p.seq q,f.link g,by rw [v];change x.index 29+2=X+2;rw [cur],by rw [a,md,mr];rfl⟩

theorem swapsRun (sc : Scalars P) (u : Input F P)
    (g : words (tape x) X us) (lo : 49≤X)
    (cur : x.index 29=X) (last : x.index 13=X+2*us.length) :
    ∃ y,Runs sc u turnAll x y (13*us.length+1) ∧ Quiet x y ∧
      y.index 31=swaps us (x.index 31) := by
  induction us generalizing x X with
  | nil =>
    have done : test x (.le 13 29) := by rw [test,last,cur,List.length_nil];omega
    exact ⟨x,(Runs.stop sc u done swivel).mono (by omega),Untouched.refl _ _ _,rfl⟩
  | cons e us ih =>
    obtain ⟨d,r⟩ := e
    rw [List.length_cons] at last ⊢
    have go : ¬test x (.le 13 29) := by rw [test,last,cur];omega
    obtain ⟨m,p,h,v,k⟩ := swivelRun (d:=d) (r:=r) sc u cur lo g.1 g.2.1
    obtain ⟨y,q,f,done⟩ := ih (h.words (by omega : 49≤X+2) g.2.2) (by omega) v
      (by rw [h.same _ (by decide),last];omega)
    exact ⟨y,(Runs.again go p q).mono (by omega),h.link f,by rw [done,k,swaps]⟩

#print axioms swapsRun
end Reroll
end PortGauge

