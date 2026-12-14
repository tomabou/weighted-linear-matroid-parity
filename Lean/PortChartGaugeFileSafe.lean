import PortChartGaugeFilePrimeRun

/-! Exact inter-epoch footprint, including preservation of the active matrix directory, prior tags, and both retained route regions. This frame does not protect the recycled low slot/descriptor bank itself. -/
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

namespace Files
open PortChart.Exit (Books)
open PortChart.Exit.Compact (Alias ledger)
open PortArm (owner slot Directory)
open PortRole (bank)
open PortScanArena (mark)
open PortSignedCap (roleAt)
open PortGauge.Trim.Pack (Stamped Seal)
variable {F₀ D₀ S₁ M₁ C₁ R₁ Q₁ H₀ T₀ : Nat} {v₀ : Books P}
    {a₀ b₀ : Alias} {d₁ : ForestLine.Executable.Desk F P} {f : Nat→Nat}
    {ms : Nat→Option Nat}

variable {past : Nat→Nat}
open PortSignedCap (exclude)

namespace Repair
variable {a' b' t' m' h' n' : Nat} {ptr orig aux : Nat→Nat} {α : Ctrl F P}

open PortRefresh (Plan)
open PortArm.Donor (Tagged)
variable {rr : PortRoster.Roster}

def spare (R V N i : Nat) :=
  (i<10 ∨ 49≤i) ∧ (i<rootCell R N ∨ rootCell R N+2≤i) ∧
    (i<V ∨ V+12*N≤i ∧ i<V+14*N ∨ tail V N≤i)

structure Safe (x y : Ctrl F P) (R V N : Nat) : Prop where
  keep : ∀ i,spare R V N i → y.index i=x.index i
  field : y.field=x.field
  val : ∀ i,i<V ∨ V+8*N≤i → y.value i=x.value i
  res : y.result=x.result

theorem Safe.untouched (h : Untouched x y 10 48) (R V N : Nat) : Safe x y R V N :=
  ⟨fun _ e=>h.same _ (by have :=e.1;omega),h.field,fun i _=>congrFun h.val i,h.res⟩

theorem Safe.trans (f : Safe x y R V N) (g : Safe y z R V N) : Safe x z R V N :=
  ⟨fun i e=>(g.keep _ e).trans (f.keep i e),g.field.trans f.field,
    fun i e=>(g.val _ e).trans (f.val i e),g.res.trans f.res⟩

theorem Baseline.safe (q : Baseline x y R V N) (s : Space R V T N d) :
    Safe x y R V N := by
  have p:=s.bounds
  refine ⟨?_,q.field,fun i _=>congrFun q.val i,q.res⟩
  intro i a
  apply q.keep
  unfold spare tail at a
  unfold anchored mirror
  omega

theorem Held.safe (q : Held x y V N) (s : Space R V T N d) :
    Safe x y R V N := by
  have p:=s.bounds
  refine ⟨?_,q.field,q.val,q.res⟩
  intro i a
  apply q.keep
  unfold spare tail at a
  unfold Files.stable tail
  omega

theorem Safe.low (q : Safe x y R V N) (s : Space R V T N d)
    (i : Nat) (e : i<10 ∨ 49≤i) (b : i<R+298*N) :
    y.index i=x.index i := by
  have :=s.upper
  exact q.keep _ (by unfold spare rootCell;omega)

theorem Safe.high (q : Safe x y R V N) (s : Space R V T N d) (i : Nat) (e : tail V N≤i) :
    y.index i=x.index i := by
  have :=s.upper
  have :=s.nonzero
  unfold tail at e
  exact q.keep _ (by unfold spare rootCell tail;omega)

theorem Safe.auxiliary (q : Safe x y R V N) (s : Space R V T N d)
    (i : Nat) (lo : V+12*N≤i) (hi : i<V+14*N) : y.index i=x.index i := by
  have :=s.upper
  have :=s.nonzero
  exact q.keep _ (by unfold spare rootCell;omega)

theorem Baseline.home (q : Baseline x y R V (physical n))
    (s : Space R V T (physical n) v₀.cs.length)
    (h : Home x n R V v₀ f past) : Home y n R V v₀ f past := by
  have a:=s.nonzero
  have b:=s.upper
  have d:=s.length
  have keep (i : Nat) (p : V≤i) (r : i<V+14*physical n ∨ V+16*physical n≤i) :=
    q.keep _ (by unfold anchored rootCell mirror;omega : anchored R V (physical n) i)
  refine ⟨h.distinct,h.short,h.inside,h.unique,?_,?_⟩
  · intro k m
    obtain ⟨lo,hi,u,_⟩:=h.interval m
    refine (h.data k m).move ?_ ?_ ?_
    · intro i x y;exact keep _ (by omega) (by omega)
    · intro i x y;exact keep _ (by omega) (by omega)
    simp only [Deck.value,q.val]
  intro i e
  have z:=h.address i e
  rw [List.length_reverse] at e
  have k (j : Nat) (l : j≤3) :=
    keep (links V (physical n) i+j) (by unfold links;omega) (by unfold links;omega)
  exact ⟨(k 0 (by decide)).trans z.price,(k 2 (by decide)).trans z.left,(k 3 (by decide)).trans z.right⟩

theorem Safe.tags (q : Safe x y R V N) (s : Space R V T N d)
    (h : Tagged (R+256*N) N x ms) : Tagged (R+256*N) N y ms := by
  have a:=s.nonzero
  intro i e
  exact (q.low s _ (by unfold PortArm.Donor.bank;omega)
    (by unfold PortArm.Donor.bank;omega)).trans (h i e)

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem Safe.plan (q : Safe x y R V (physical u.n)) (s : Space R V T (physical u.n) d)
    (h : Plan t u R x rr d₁) : Plan t u R y rr d₁ := by
  have a:=s.nonzero
  have b:=s.upper
  have c:=h.arena.above
  have g:=PortFreshBank.before t u
  unfold PortFreshBank.top at c
  apply h.relocated
  · have k:=ceiling t
    intro i e
    exact q.low s _ (by omega) (by omega)
  intro i e
  have l:=h.bound i e
  have p:=h.prices i e
  unfold PortDeadlineMerge.key PortLaunch.Records.ptr at p ⊢
  unfold positions at g
  unfold physical at b a l
  rw [q.val _ (by omega),q.val _ (by omega)]
  exact p

omit [IntModule P] [LE P] [DecidableLE P] [DecidableEq F] in
theorem Safe.live (q : Safe x y R (vault u.n R) (physical u.n))
    (h : Space R (vault u.n R) (roof u.n R) (physical u.n) d)
    (ar : Arena t u R x) (b : Live t u s x) : Live t u s y := by
  have p:=h.nonzero
  have hi:=ar.safe
  have m:=ar.above
  have g:=PortScanArena.below t u
  have lo:=ceiling t
  have gap : tail (vault u.n R) (physical u.n) ≤ limit u.n R := by
    have e:=h.bounds
    have x:=Nat.mul_le_mul_left (physical u.n) (Nat.le_mul_of_pos_right (physical u.n) (FiveBound.width_pos (n:=u.n) (by unfold physical at p;omega)))
    unfold limit PortScanGrow.capacity PortScanGrow.factor vault tail
    rw [Nat.mul_comm (width u.n) 1024,Nat.mul_left_comm (physical u.n) 1024,Nat.mul_left_comm (physical u.n) 1024]
    omega
  refine StencilPivotWindow.keep b ?_ (fun i _=>congrFun q.field i)
  intro i e
  change i<7 ∨ i=9 ∨ header t≤i ∧ i<key t u.n ∨ x.index (header t+1)≤i at e
  change _ ∧ _ ∧ _ ∧ key t u.n≤PortFreshBank.top t u at g
  by_cases k : x.index (header t+1)≤i
  · exact q.high h _ (by omega)
  exact q.low h _ (by omega) (by omega)

#print axioms Safe.plan
#print axioms Safe.live

end Repair

end Files
end Yard
end Trim
end PortGauge
