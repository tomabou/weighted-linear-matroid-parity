import PortChartGaugeTrimDeliver

/-! Pin the exact index of every retained cut mask. Stored prices can be reused by the next post-phase compiler. -/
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


open Trim (ptrs)
theorem Typed.book (a : Typed x N S E A w M T C L J ks) :
    Booklet x N S E A w J ks := by
  induction ks generalizing J with
  | nil => trivial
  | cons k ks ih => exact ⟨a.1.base,ih a.2⟩

theorem Booklet.merge (a : Booklet x N S E A w J xs)
    (b : Booklet x N S E A w (J+7*xs.length) ys) : Booklet x N S E A w J (xs++ys) := by
  induction xs generalizing J with
  | nil => simpa using b
  | cons i xs ih =>
    rw [List.length_cons,show J+7*(xs.length+1)=J+7+7*xs.length by omega] at b
    exact ⟨a.1,ih a.2 b⟩

theorem mergePtrs (a : Trim.ptrs x N J R xs)
    (b : Trim.ptrs x N (J+7*xs.length) (R+N*xs.length) ys) :
    Trim.ptrs x N J R (xs++ys) := by
  induction xs generalizing J R with
  | nil => simpa using b
  | cons i xs ih =>
    rw [List.length_cons,Nat.mul_succ N,show J+7*(xs.length+1)=J+7+7*xs.length by omega,
      show R+(N*xs.length+N)=R+N+N*xs.length by omega] at b
    exact ⟨a.1,ih a.2 b⟩

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P}

theorem pinLoop (sc : Scalars P) (u : Input F P)
    (r : Booklet x N S E A w J ks) (bounded : ∀k∈ks,tip w k<N) (pins : Trim.ptrs x N J R ks)
    (a : ScalarsAt x S E M T C L) (pos : x.index 27=J) (last : J+7*ks.length=E) :
    ∃ y,Runs sc u faceLoop x y (ks.length*(7*N+25)+1) ∧
      Patch x y J E ∧ Typed y N S E A w M T C L J ks ∧ Trim.ptrs y N J R ks := by
  induction ks generalizing x J R with
  | nil =>
    have done : test x (.le 18 27) := by rw [test,a.last,pos];simp at last;omega
    exact ⟨x,(Runs.stop sc u done face).mono (by omega),Patch.refl _ _ _,trivial,trivial⟩
  | cons k ks ih =>
    rw [List.length_cons] at last ⊢
    have go : ¬test x (.le 18 27) := by rw [test,a.last,pos];omega
    have fit := bounded k List.mem_cons_self
    have c := r.1
    have lo := c.base.low
    obtain ⟨y,p,f,cur,b,d,e,t,l,m,j⟩ := faceRun sc u pos lo a.zero a.left a.mid a.right
      c.pivot a.base a.mask c.mode
    have tail : Booklet y N S E A w (J+7) ks := r.2.keep f (by omega) (by omega)
    have tailPtr : Trim.ptrs y N (J+7) (R+N) ks := pins.2.move (fun _ d _=>f.high (by omega) (.inr d))
    obtain ⟨z,q,g,data,ptr⟩ := ih tail (fun _ a=>bounded _ (List.mem_cons_of_mem _ a))
      tailPtr (a.move f lo) cur (by omega)
    have h : Partial y N S E A w J k M T C L := ⟨c.move f (by omega) l m j,b,d,e,t⟩
    exact ⟨z,(Runs.again go p q).mono (by rw [Nat.succ_mul ks.length (7*N+25)];omega),
      f.append g (by omega) (by omega),⟨h.keep g (by omega) (by omega),data⟩,
      ⟨(g.high (by omega) (by omega)).trans (j.trans pins.1),ptr⟩⟩

theorem pins (sc : Scalars P) (u : Input F P)
    (r : Booklet x N S E A w J ks) (bounded : ∀k∈ks,tip w k<N) (pins : Trim.ptrs x N J R ks)
    (a : ScalarsAt x S E M T C L) (pos : x.index 26=J) (last : J+7*ks.length=E)
    (lo : 49≤J) :
    ∃ y,Runs sc u faces x y (ks.length*(7*N+25)+2) ∧
      Patch x y J E ∧ Typed y N S E A w M T C L J ks ∧ Trim.ptrs y N J R ks := by
  let z := setI x 27 (x.index 26)
  have p : Runs sc u (block [.mov 27 26]) x z 1 := straight sc u x _
  have f : Patch x z J J :=
    ⟨fun _ h _=>set_ne _ _ (by unfold fixed at h;omega),rfl,rfl,rfl⟩
  have initial : Trim.ptrs z N J R ks := pins.move (fun _ j _=>f.high (by omega) (.inr j))
  obtain ⟨y,q,g,data,pp⟩ := pinLoop sc u (r.keep f (by omega) (by omega)) bounded initial
    (a.move f lo) ((set_eq _ _ _).trans pos) last
  exact ⟨y,(p.seq q).mono (by omega),f.append g (by omega) (by omega),data,pp⟩

#print axioms pins
end Form
end PortGauge

