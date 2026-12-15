import PortChartGaugeTrimLane

/-! In-place mask clipping on all resident gates. Input polarities come from the actual card bank; the result discards every retired dummy slot. -/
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

def stripes (x : Ctrl F P) (N : Nat) (fs : Nat→Nat→Bool) :
    Nat→Nat→List Nat→Prop
  | _,_,[] => True
  | B,R,k::ks => x.index (B+3)=R ∧ (∀i<N,x.index (R+i)=(fs k i).toNat) ∧
      stripes x N fs (B+7) (R+N) ks

theorem stripes.keep (m : stripes x N fs B R ks)
    (f : ∀i,B≤i ∧ i<B+7*ks.length ∨ R≤i ∧ i<R+N*ks.length → y.index i=x.index i) :
    stripes y N fs B R ks := by
  induction ks generalizing B R with
  | nil => trivial
  | cons k ks ih =>
    rw [List.length_cons,Nat.mul_succ N] at f
    refine ⟨(f _ (by omega)).trans m.1,?_,ih m.2.2 ?_⟩
    · intro i hi;exact (f _ (by omega)).trans (m.2.1 i hi)
    intro i l;exact f i (by omega)

def all := loop (.le 18 35) lane
def fee (N n : Nat) := n*(laneFee N+2)+1

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P}

theorem allRun (sc : Scalars P) (u : Input F P) (tab : slots x M N ys)
    (dim : x.index 1=N) (cur : x.index 35=B) (stop : x.index 18=B+7*ks.length)
    (start : x.index 24=M) (lo : 49≤M) (l : M+N≤B) (r : B+7*ks.length≤R)
    (data : stripes x N fs B R ks) :
    ∃ y,Runs sc u all x y (fee N ks.length) ∧ Patch x y R (R+N*ks.length) ∧
      stripes y N (fun k=>trim ys (fs k)) B R ks := by
  induction ks generalizing x B R with
  | nil =>
    have done : test x (.le 18 35) := by rw [test,stop,cur];simp
    exact ⟨x,(Runs.stop sc u done lane).mono (by simp [fee]),Patch.refl _ _ _,trivial⟩
  | cons k ks ih =>
    rw [List.length_cons] at stop r ⊢
    have go : ¬test x (.le 18 35) := by rw [test,stop,cur];omega
    obtain ⟨v,p,f,next,a⟩ := laneRun sc u tab dim cur data.1 (by omega) start lo (by omega) data.2.1
    have eq (j : Nat) (h : j≤26) (ne : j≠11) : v.index j=x.index j := f.low (by omega) h ne
    obtain ⟨y,q,g,b⟩ := ih (tab.after f lo (by omega)) ((eq _ (by decide) (by decide)).trans dim)
      next (by rw [eq _ (by decide) (by decide),stop];omega)
      ((eq _ (by decide) (by decide)).trans start) (by omega)
      (R:=R+N) (by omega) (data.2.2.keep (fun _ h=>f.high (by omega) (by omega)))
    have sum : R+N*(ks.length+1)=R+N+N*ks.length := by rw [Nat.mul_succ];omega
    refine ⟨y,(Runs.again go p q).mono (by unfold fee;rw [Nat.succ_mul];omega),
      ?_,?_,?_,b⟩
    · rw [sum];exact f.append g (by omega) (by omega)
    · rw [g.high (i:=B+3) (by omega) (by omega),f.high (i:=B+3) (by omega) (by omega),data.1]
    intro i hi
    rw [g.high (i:=R+i) (by omega) (by omega),a _ hi]

#print axioms allRun
end Trim
end PortGauge
