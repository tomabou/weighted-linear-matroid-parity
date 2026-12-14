import PortChartGaugeSwivel

/-! The row/column assignment comes from the actual ordered names. A failed membership comparison leaves the sentinel unchanged; no table of membership decisions is supplied. -/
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

def loReg (row : Bool) := if row then 14 else 15
def hiReg (row : Bool) := if row then 15 else 16
def destReg (row : Bool) := if row then 24 else 25
def touch := block [.get 30 29,.inc 29] ;;ₚ equal 28 30 (block [.mov 31 28]) skip
def search (row : Bool) := loop (.le (hiReg row) 29) touch
def begin (row : Bool) := block [.mov 29 (loReg row),.mov 31 1]
def lookup (row : Bool) := begin row ;;ₚ search row

theorem loRegBound (r : Bool) : 12≤loReg r ∧ loReg r≤26 := by cases r <;> decide
theorem hiRegBound (r : Bool) : 12≤hiReg r ∧ hiReg r≤26 := by cases r <;> decide
theorem destBound (r : Bool) : 12≤destReg r ∧ destReg r≤26 := by cases r <;> decide

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P}

theorem touchRun (sc : Scalars P) (u : Input F P)
    (cur : x.index 29=Y) (idx : x.index 28=i) (tag : x.index Y=k) :
    ∃ y,Runs sc u touch x y 5 ∧ Quiet x y ∧ y.index 29=Y+1 ∧
      y.index 31=if i=k then i else x.index 31 := by
  let z := after sc x [.get 30 29,.inc 29]
  have p : Runs sc u (block [.get 30 29,.inc 29]) x z 2 := straight sc u x _
  have f : Quiet x z := by
    refine ⟨?_,rfl,rfl,rfl⟩;intro j h
    simp only [z,after,act];repeat rw [set_ne _ _ (by omega)]
  have seen : z.index 30=k := by change x.index (x.index 29)=_;rw [cur,tag]
  have label : z.index 28=i := idx
  have a : z.index 29=Y+1 := congrArg (·+1) cur
  by_cases e : i=k
  · have q : z.index 28=z.index 30 := by rw [label,seen,e]
    have h : Quiet z (setI z 31 (z.index 28)) :=
      ⟨fun _ g=>set_ne _ _ (by omega),rfl,rfl,rfl⟩
    exact ⟨_,p.seq (Runs.eq q (straight sc u z [.mov 31 28]) skip),f.link h,a,
      by rw [ite_eq_left e];exact label⟩
  have q : z.index 28≠z.index 30 := by rw [label,seen];exact e
  exact ⟨_,p.seq (Runs.ne q (Runs.skip sc u z) (block [.mov 31 28])),f,a,by rw [ite_eq_right e];rfl⟩

theorem searchRun (sc : Scalars P) (u : Input F P) (row : Bool)
    (g : Raw x Y ys) (lo : 49≤Y) (idx : x.index 28=i)
    (cur : x.index 29=Y) (last : x.index (hiReg row)=Y+ys.length) :
    ∃ y,Runs sc u (search row) x y (7*ys.length+1) ∧ Quiet x y ∧
      y.index 31=if i∈ys then i else x.index 31 := by
  induction ys generalizing x Y with
  | nil =>
    have done : test x (.le (hiReg row) 29) := by rw [test,last,cur,List.length_nil];omega
    exact ⟨x,(Runs.stop sc u done touch).mono (by omega),Untouched.refl _ _ _,by simp⟩
  | cons k ys ih =>
    rw [List.length_cons] at last ⊢
    have go : ¬test x (.le (hiReg row) 29) := by rw [test,last,cur];omega
    obtain ⟨m,p,h,v,d⟩ := touchRun sc u cur idx g.1
    have bound := hiRegBound row
    obtain ⟨y,q,f,a⟩ := ih (g.2.keep (h.patch 0 0) (by omega) (by omega))
      (by omega) ((h.same _ (by decide)).trans idx) v
      (by rw [h.same _ (by omega),last];omega)
    refine ⟨y,(Runs.again go p q).mono (by omega),h.link f,?_⟩
    rw [a,d]
    by_cases e : i∈ys <;> simp [e]

theorem lookupRun (sc : Scalars P) (u : Input F P) (row : Bool)
    (g : Raw x Y ys) (lo : 49≤Y) (idx : x.index 28=i) (n : x.index 1=N)
    (cur : x.index (loReg row)=Y) (last : x.index (hiReg row)=Y+ys.length) :
    ∃ y,Runs sc u (lookup row) x y (7*ys.length+3) ∧ Quiet x y ∧
      y.index 31=if i∈ys then i else N := by
  let z := setI (setI x 29 (x.index (loReg row))) 31 (x.index 1)
  have p : Runs sc u (begin row) x z 2 := straight sc u x [.mov 29 (loReg row),.mov 31 1]
  have f : Quiet x z := by
    refine ⟨?_,rfl,rfl,rfl⟩;intro j h
    unfold z;rw [set_ne _ _ (by omega),set_ne _ _ (by omega)]
  have init : z.index 31=N := n
  have bound := hiRegBound row
  obtain ⟨y,q,h,d⟩ := searchRun sc u row (g.keep (f.patch 0 0) lo (by omega)) lo
    ((f.same _ (by decide)).trans idx) cur ((f.same _ (by omega)).trans last)
  exact ⟨y,(p.seq q).mono (by omega),f.link h,by rw [d,init]⟩

#print axioms lookupRun
end Reroll
end PortGauge

