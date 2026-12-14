import PortChartGaugeParcel

/-! One pass over the actually visited suffix of the price ledger. Each new cut is compiled exactly once, with all earlier masks and later raw cards preserved. -/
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

open PortChart.Exit (Books)
open PortChart.Exit.Reopen (tip)
open PortChart.Exit.Reopen.Gauge (row)
open PortChart.Exit.Reopen.Gauge.Device (rotate)
variable {w : Books P} {ks : List Nat}

structure ScalarsAt (x : Ctrl F P) (S E M T C L : Nat) : Prop where
  base : x.index 16=S
  last : x.index 18=E
  zero : x.index 20=0
  mask : x.index 22=M
  left : x.index 23=T
  mid : x.index 24=C
  right : x.index 25=L

theorem ScalarsAt.move (a : ScalarsAt x S E M T C L) (p : Patch x y U V)
    (lo : 49≤U) : ScalarsAt y S E M T C L := by
  exact ⟨(p.low lo (by decide) (by decide)).trans a.base,(p.low lo (by decide) (by decide)).trans a.last,
    (p.low lo (by decide) (by decide)).trans a.zero,(p.low lo (by decide) (by decide)).trans a.mask,
    (p.low lo (by decide) (by decide)).trans a.left,(p.low lo (by decide) (by decide)).trans a.mid,
    (p.low lo (by decide) (by decide)).trans a.right⟩

def faceLoop := loop (.le 18 27) face
def faces := block [.mov 27 26] ;;ₚ faceLoop
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P}

theorem faceLoopRun (sc : Scalars P) (u : Input F P)
    (r : Booklet x N S E A w J ks) (bounded : ∀k∈ks,tip w k<N)
    (a : ScalarsAt x S E M T C L) (pos : x.index 27=J) (last : J+7*ks.length=E) :
    ∃ y,Runs sc u faceLoop x y (ks.length*(7*N+25)+1) ∧
      Patch x y J E ∧ Typed y N S E A w M T C L J ks := by
  induction ks generalizing x J with
  | nil =>
    have done : test x (.le 18 27) := by rw [test,a.last,pos];simp at last;omega
    exact ⟨x,(Runs.stop sc u done face).mono (by omega),Patch.refl _ _ _,trivial⟩
  | cons k ks ih =>
    rw [List.length_cons] at last ⊢
    have go : ¬test x (.le 18 27) := by rw [test,a.last,pos];omega
    have fit := bounded k List.mem_cons_self
    have c := r.1
    have lo := c.base.low
    obtain ⟨y,p,f,cur,b,d,e,t,l,m,j⟩ := faceRun sc u pos lo a.zero a.left a.mid a.right
      c.pivot a.base a.mask c.mode
    have tail : Booklet y N S E A w (J+7) ks := r.2.keep f (by omega) (by omega)
    obtain ⟨z,q,g,data⟩ := ih tail (fun _ a=>bounded _ (List.mem_cons_of_mem _ a))
      (a.move f lo) cur (by omega)
    have h : Partial y N S E A w J k M T C L := ⟨c.move f (by omega) l m j,b,d,e,t⟩
    exact ⟨z,(Runs.again go p q).mono (by rw [Nat.succ_mul ks.length (7*N+25)];omega),
      f.append g (by omega) (by omega),h.keep g (by omega) (by omega),data⟩

theorem facesRun (sc : Scalars P) (u : Input F P)
    (r : Booklet x N S E A w J ks) (bounded : ∀k∈ks,tip w k<N)
    (a : ScalarsAt x S E M T C L) (pos : x.index 26=J) (last : J+7*ks.length=E)
    (lo : 49≤J) :
    ∃ y,Runs sc u faces x y (ks.length*(7*N+25)+2) ∧
      Patch x y J E ∧ Typed y N S E A w M T C L J ks := by
  let z := setI x 27 (x.index 26)
  have p : Runs sc u (block [.mov 27 26]) x z 1 := straight sc u x _
  have f : Patch x z J J :=
    ⟨fun _ h _=>set_ne _ _ (by unfold fixed at h;omega),rfl,rfl,rfl⟩
  obtain ⟨y,q,g,data⟩ := faceLoopRun sc u (r.keep f (by omega) (by omega)) bounded
    (a.move f lo) ((set_eq _ _ _).trans pos) last
  exact ⟨y,(p.seq q).mono (by omega),f.append g (by omega) (by omega),data⟩

#print axioms facesRun
end Form
end PortGauge

