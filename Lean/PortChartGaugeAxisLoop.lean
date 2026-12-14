import PortChartGaugeAxisStep

/-! Streaming the physical row and column labels once independent of the number of gate copies. No sorting or precomputed score address is required. -/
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
namespace Form
variable {F P : Type} {u : Input F P} {t : Table} {d r : Nat} {x y z : Ctrl F P}
    {i j k n p : Nat} {ys : List Nat} {H : Nat→Bool} {rev : Bool} {s s₂ : Store F}
    {l : Nat} {a : Recipe .rect (2*l) (4*l+1)}

open PortChart.Replay (Untouched hop jumped hopRun)
open Seek (Query Ready Bank Cells)
variable {K A B J M N R E W : Nat} {q : Query P}

open Deck (Addresses Geometry)
open Cache (upper lower)
variable {S D L V U X T C : Nat} {rs cs xs : List Nat}

def Raw (x : Ctrl F P) : Nat→List Nat→Prop
  | _,[] => True
  | X,i::xs => x.index X=i ∧ Raw x (X+1) xs

theorem Raw.keep (r : Raw x X xs) (h : Patch x y T L)
    (lo : 49≤X) (hi : L≤X) : Raw y X xs := by
  induction xs generalizing X with
  | nil => trivial
  | cons i xs ih => exact ⟨(h.high lo (.inr hi)).trans r.1,ih r.2 (by omega) (by omega)⟩

theorem earlier (a : Addresses M S x T xs) (h : Patch x y J E)
    (lo : 49≤T) (hi : T+4*xs.length≤J) : Addresses M S y T xs := by
  induction xs generalizing T with
  | nil => trivial
  | cons i xs ih =>
    obtain ⟨u,v,p,q,r⟩ := a
    rw [List.length_cons] at hi
    exact ⟨(h.high lo (by omega)).trans u,(h.high (by omega) (by omega)).trans v,
      (h.high (by omega) (by omega)).trans p,(h.high (by omega) (by omega)).trans q,
      ih r (by omega) (by omega)⟩

theorem divide (a : Addresses M S x T (rs++cs)) :
    Addresses M S x T rs ∧ Addresses M S x (T+4*rs.length) cs := by
  induction rs generalizing T with
  | nil => exact ⟨trivial,by simpa using a⟩
  | cons i xs ih =>
    obtain ⟨u,v,p,q,r⟩ := a
    obtain ⟨h,g⟩ := ih r
    exact ⟨⟨u,v,p,q,h⟩,by rw [List.length_cons,show T+4*(xs.length+1)=T+4+4*xs.length by omega];exact g⟩

def axesLoop := loop (.le 25 27) axis
def axesBegin := block [.mov 27 23,.mov 28 10]
def axes := axesBegin ;;ₚ axesLoop
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P}

theorem loopRun (sc : Scalars P) (u : Input F P)
    (r : Raw x X xs) (bounded : ∀i∈xs,i<N)
    (lo : 49≤T) (hi : T+4*xs.length≤X)
    (pos : x.index 27=T) (src : x.index 28=X)
    (m : x.index 22=M) (price : x.index 16=S)
    (last : x.index 25=T+4*xs.length) :
    ∃ y,Runs sc u axesLoop x y (xs.length*(11*N+22)+1) ∧
      Patch x y T (T+4*xs.length) ∧ Addresses M S y T xs := by
  induction xs generalizing x T X with
  | nil =>
    have done : test x (.le 25 27) := by rw [test,last,pos,List.length_nil];omega
    exact ⟨x,(Runs.stop sc u done axis).mono (by omega),Patch.refl _ _ _,trivial⟩
  | cons i xs ih =>
    rw [List.length_cons] at last hi ⊢
    have go : ¬test x (.le 25 27) := by rw [test,last,pos];omega
    have fit := bounded i List.mem_cons_self
    obtain ⟨y,p,f,a,b,c,d,e,k⟩ := axisRun sc u pos lo src r.1 m price
    have tail := r.2.keep f (by omega) (by omega)
    obtain ⟨z,q,g,data⟩ := ih tail (fun _ a=>bounded _ (List.mem_cons_of_mem _ a))
      (by omega) (by omega) a b ((f.low lo (by decide) (by decide)).trans m)
      ((f.low lo (by decide) (by decide)).trans price)
      (by rw [f.low lo (by decide) (by decide),last];omega)
    rw [show T+4*(xs.length+1)=T+4+4*xs.length by omega]
    refine ⟨z,(Runs.again go p q).mono ?_,f.append g (by omega) (by omega),
      (g.high lo (by omega)).trans c,(g.high (by omega) (by omega)).trans d,
      (g.high (by omega) (by omega)).trans e,(g.high (by omega) (by omega)).trans k,data⟩
    rw [Nat.succ_mul xs.length (11*N+22)];omega

theorem axesRun (sc : Scalars P) (u : Input F P)
    (r : Raw x X xs) (bounded : ∀i∈xs,i<N)
    (lo : 49≤T) (hi : T+4*xs.length≤X)
    (pos : x.index 23=T) (src : x.index 10=X)
    (m : x.index 22=M) (price : x.index 16=S)
    (last : x.index 25=T+4*xs.length) :
    ∃ y,Runs sc u axes x y (xs.length*(11*N+22)+3) ∧
      Patch x y T (T+4*xs.length) ∧ Addresses M S y T xs := by
  let z := setI (setI x 27 (x.index 23)) 28 (x.index 10)
  have p : Runs sc u axesBegin x z 2 := straight sc u x [.mov 27 23,.mov 28 10]
  have f : Patch x z T T := by
    refine ⟨?_,rfl,rfl,rfl⟩; intro i h _;unfold fixed at h
    unfold z; rw [set_ne _ _ (by omega),set_ne _ _ (by omega)]
  obtain ⟨y,q,g,a⟩ := loopRun sc u (r.keep f (by omega) (by omega)) bounded lo hi
    (by unfold z;rw [set_ne _ _ (by decide),set_eq,pos])
    (by unfold z;rw [set_eq,src]) ((f.low lo (by decide) (by decide)).trans m)
    ((f.low lo (by decide) (by decide)).trans price)
    ((f.low lo (by decide) (by decide)).trans last)
  exact ⟨y,(p.seq q).mono (by omega),f.append g (by omega) (by omega),a⟩

#print axioms axesRun
end Form
end PortGauge

