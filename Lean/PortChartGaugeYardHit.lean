import PortChartGaugeYardRun

/-! Scan the physical selected walk. Equality is tested by paired index comparisons and exact integer sentinels. The all-zero ground label is legal. -/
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

open ForestLine.Executable (Proposal)
open PortChart.Exit (Harvest Annotated rack reserve)
open PortBatchArchive (Banks)
open PortChart.Exit.Reopen (tip)
open PortChart.Exit.Reopen.Gauge (row)
open PortChart.Exit.Reopen.Gauge.Device (rotate)
open StencilPivotQueue (Pairs)
open StencilClipSpec (agrees)
open ParityPriceDigits (count)
open ParityPrice (Lex)
open ParityPeelPass (Gate)
variable {h : Harvest F P} {S₀ : Labels} {B₀ N₀ : List Nat}
   {v : PortPrefix.Book F P} {r₀ : PortRoster.Roster} {xs₀ : Pairs} {d₀ : PortPivot.Bid}
   {resume : Nat} {w : Ctrl F P} {p₀ : Region} {b : Proposal F (Lex P)}

namespace Yard
open PortScanSort (levels)
open PortScanArena (Arena limit)
open PortFreshBank (top)
variable {R₀ Q : Nat}

namespace Ink
open PortChart.Exit (Books)
open PortTwin.Masks (Draft drafts)
variable {w₀ : Books P} {L₀ ks₀ : List Nat} {R₁ T₁ O N₀ P₀ H₀ : Nat} {copy : Bool}

abbrev Quiet (x y : Ctrl F P) := Untouched x y 17 19

theorem Quiet.link (a : Quiet x y) (b : Quiet y z) : Quiet x z :=
  ⟨fun _ h=>(b.same _ h).trans (a.same _ h),b.field.trans a.field,b.val.trans a.val,b.res.trans a.res⟩

def touch := block [.get 18 17,.inc 17] ;;ₚ equal 12 18 (block [.mov 19 12]) skip
def search := loop (.le 20 17) touch
def detect := block [.mov 17 28,.mov 19 12,.inc 19] ;;ₚ search

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}
theorem touchRun (sc : Scalars P) (u : Input F P)
    (cur : x.index 17=Y) (idx : x.index 12=i) (tag : x.index Y=k) :
    ∃ y,Runs sc u touch x y 5 ∧ Quiet x y ∧ y.index 17=Y+1 ∧
      y.index 19=if i=k then i else x.index 19 := by
  let z := after sc x [.get 18 17,.inc 17]
  have p : Runs sc u (block [.get 18 17,.inc 17]) x z 2 := straight sc u x _
  have f : Quiet x z := by
    refine ⟨?_,rfl,rfl,rfl⟩;intro j h
    simp only [z,after,act];repeat rw [set_ne _ _ (by omega)]
  have seen : z.index 18=k := by change x.index (x.index 17)=_;rw [cur,tag]
  have label : z.index 12=i := idx
  have a : z.index 17=Y+1 := congrArg (·+1) cur
  by_cases e : i=k
  · have q : z.index 12=z.index 18 := by rw [label,seen,e]
    have h : Quiet z (setI z 19 (z.index 12)) :=
      ⟨fun _ g=>set_ne _ _ (by omega),rfl,rfl,rfl⟩
    exact ⟨_,p.seq (Runs.eq q (straight sc u z [.mov 19 12]) skip),f.link h,a,
      by rw [ite_eq_left e];exact label⟩
  have q : z.index 12≠z.index 18 := by rw [label,seen];exact e
  exact ⟨_,p.seq (Runs.ne q (Runs.skip sc u z) (block [.mov 19 12])),f,a,by rw [ite_eq_right e];rfl⟩

theorem searchRun (sc : Scalars P) (u : Input F P)
    (g : Raw x Y ys) (lo : 49≤Y) (idx : x.index 12=i)
    (cur : x.index 17=Y) (last : x.index 20=Y+ys.length) :
    ∃ y,Runs sc u search x y (7*ys.length+1) ∧ Quiet x y ∧
      y.index 19=if i∈ys then i else x.index 19 := by
  induction ys generalizing x Y with
  | nil =>
    have done : test x (.le 20 17) := by rw [test,last,cur,List.length_nil];omega
    exact ⟨x,(Runs.stop sc u done touch).mono (by omega),Untouched.refl _ _ _,by simp⟩
  | cons k ys ih =>
    rw [List.length_cons] at last ⊢
    have go : ¬test x (.le 20 17) := by rw [test,last,cur];omega
    obtain ⟨m,p,h,v,d⟩ := touchRun sc u cur idx g.1
    obtain ⟨y,q,f,a⟩ := ih (rawMove g.2 (fun _ l _=>h.same _ (by omega)))
      (by omega) ((h.same _ (by decide)).trans idx) v
      (by rw [h.same _ (by omega),last];omega)
    refine ⟨y,(Runs.again go p q).mono (by omega),h.link f,?_⟩
    rw [a,d]
    by_cases e : i∈ys <;> simp [e]


theorem detectRun (sc : Scalars P) (u : Input F P)
    (g : Raw x Y ys) (lo : 49≤Y) (idx : x.index 12=i)
    (cur : x.index 28=Y) (last : x.index 20=Y+ys.length) :
    ∃ y,Runs sc u detect x y (7*ys.length+4) ∧ Quiet x y ∧
      (test y (.le 19 12) ↔ i∈ys) := by
  let z:=after sc x [.mov 17 28,.mov 19 12,.inc 19]
  have p : Runs sc u (block [.mov 17 28,.mov 19 12,.inc 19]) x z 3 := straight sc u x _
  have f : Quiet x z := by
    refine ⟨?_,rfl,rfl,rfl⟩
    intro k h
    simp only [z,after,act]
    repeat rw [set_ne _ _ (by omega)]
  have u₀ : z.index 19=i+1 := congrArg (·+1) idx
  obtain ⟨y,b,h,j⟩ := searchRun sc u (rawMove g (fun _ a _=>f.same _ (by omega)))
    lo idx cur last
  refine ⟨y,(p.seq b).mono (by omega),f.link h,?_⟩
  rw [test,j,u₀,(f.link h).same _ (by decide),idx]
  split <;> simp_all

#print axioms detectRun

end Ink

end Yard
end Trim
end PortGauge
