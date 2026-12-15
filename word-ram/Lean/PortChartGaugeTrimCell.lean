import PortChartGaugeAperture

/-! In-place retirement of mask bits on dead axes. A live entry contains its own name; an inactive entry contains the sentinel N. -/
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

def trim (ys : List Nat) (h : Nat→Bool) (i : Nat) := if i∈ys then h i else false
def slots (x : Ctrl F P) (M N : Nat) (ys : List Nat) :=
  ∀i<N,x.index (M+i)=if i∈ys then i else N

def off := block [.lit 31 0]
def on := block [.get 31 27]
def resolve := block [.get 30 29] ;;ₚ equal 30 1 off on
def step := resolve ;;ₚ Form.write 31 1 ;;ₚ block [.inc 28,.inc 29]

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P}

theorem resolveRun (sc : Scalars P) (u : Input F P)
    (dim : x.index 1=N) (low : 49≤R)
    (ptr : x.index 27=R+i) (lookup : x.index 29=M+i)
    (hi : i<N) (data : x.index (R+i)=(H i).toNat) (tab : slots x M N ys) :
    ∃ y,Runs sc u resolve x y 5 ∧ Untouched x y 30 31 ∧
      y.index 31=(trim ys H i).toNat := by
  let z := setI x 30 (x.index (x.index 29))
  have p : Runs sc u (block [.get 30 29]) x z 1 := straight sc u x _
  have seen : z.index 30=if i∈ys then i else N := by
    change x.index (x.index 29)=_;rw [lookup,tab i hi]
  have size : z.index 1=N := dim
  by_cases e : i∈ys
  · have ne : z.index 30≠z.index 1 := by rw [seen,ite_eq_left e,size];omega
    let y := setI z 31 (z.index (z.index 27))
    have q : Runs sc u on z y 1 := straight sc u z _
    refine ⟨y, (p.seq (Runs.ne ne q off)).mono (by decide),⟨?_,rfl,rfl,rfl⟩,?_⟩
    · intro j h;unfold y z;rw [set_ne _ _ (by omega),set_ne _ _ (by omega)]
    have pos : z.index 27=R+i := ptr
    unfold y;rw [set_eq,pos,show z=setI x 30 (x.index (x.index 29)) from rfl,set_ne _ _ (by omega),data,trim,ite_eq_left e]
  have eq : z.index 30=z.index 1 := by rw [seen,ite_eq_right e,size]
  let y := setI z 31 0
  have q : Runs sc u off z y 1 := straight sc u z _
  refine ⟨y,(p.seq (Runs.eq eq q on)).mono (by decide),⟨?_,rfl,rfl,rfl⟩,?_⟩
  · intro j h;unfold y z;rw [set_ne _ _ (by omega),set_ne _ _ (by omega)]
  rw [trim,ite_eq_right e];rfl

theorem stepRun (sc : Scalars P) (u : Input F P)
    (dim : x.index 1=N) (low : 49≤R)
    (ptr : x.index 27=R+i) (lookup : x.index 29=M+i) (count : x.index 28=i)
    (hi : i<N) (data : x.index (R+i)=(H i).toNat) (tab : slots x M N ys) :
    ∃ y,Runs sc u step x y 9 ∧ Patch x y (R+i) (R+i+1) ∧ y.index 27=R+i+1 ∧
      y.index 28=i+1 ∧ y.index 29=M+i+1 ∧ y.index 35=x.index 35 ∧
      y.index (R+i)=(trim ys H i).toNat := by
  obtain ⟨v,p,h,w⟩ := resolveRun sc u dim low ptr lookup hi data tab
  obtain ⟨z,q,g,d,r,k⟩ := Form.writeRun sc u 31 1 ((h.same _ (by decide)).trans ptr) (by omega)
  let y := after sc z [.inc 28,.inc 29]
  have a : Runs sc u (block [.inc 28,.inc 29]) z y 2 := straight sc u z _
  have l : Patch x v (R+i) (R+i+1) :=
    ⟨fun _ e _=>h.same _ (by unfold Form.fixed at e;omega),h.field,h.val,h.res⟩
  have t : Patch z y (R+i) (R+i+1) := by
    refine ⟨?_,rfl,rfl,rfl⟩
    intro j e _
    unfold Form.fixed at e
    simp only [y,after,act]
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega)]
  have fixed (j : Nat) (e : j=28 ∨ j=29 ∨ j=35) : z.index j=x.index j :=
    (k _ (by omega) (by omega)).trans (h.same _ (by omega))
  refine ⟨y,p.seq (q.seq a),l.trans (g.trans t),d,?_,?_,fixed _ (by decide),?_⟩
  · exact congrArg (·+1) ((fixed 28 (by decide)).trans count)
  · exact congrArg (·+1) ((fixed 29 (by decide)).trans lookup)
  simp only [y,after,act]
  rw [set_ne _ _ (by omega),set_ne _ _ (by omega),r,w]

#print axioms stepRun
end Trim
end PortGauge
