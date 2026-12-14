import PortChartGaugeRelabel

/-! Composition of raw physical replay, recovered canonical map and real even-slot reset. The input tracks only the current real basis; dummy slots need not have been tracked. -/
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
namespace Polish
variable {F P : Type} {u : Input F P} {t : Table} {d r : Nat} {x y z : Ctrl F P}
    {i j k n p : Nat} {ys : List Nat} {H : Nat→Bool} {rev : Bool} {s s₂ : Store F}
    {l : Nat} {a : Recipe .rect (2*l) (4*l+1)}

open PortChart.Replay (Untouched hop jumped hopRun)
open Seek (Query Ready Bank Cells)
variable {K A B J M N R E W : Nat} {q : Query P}


variable {S D L V U X T C : Nat} {rs cs xs : List Nat}

variable {rmap cmap : Nat→Nat} {dest : Nat} {mat : Nat→Nat→F}

open Deck (Gap Guard Anchor Saved Changes Still Focus Source Copy key steer steerFee)
open StencilGaugeLane (flags)
open ParityPeelPass (Gate Pivot useR useC coeffR coeffC)
open ParityInsertFlow (rows cols)
open FiveStoreBudget (tick)
open PortTwin (Cursor)
variable {g : Gate Nat} {gs : List (Gate Nat)} {col : Bool}

open ParityPriceDigits (count)
open PortBatchArchive (Banks)
open Reroll (control orderBound)
open PortController (grand)
open PortChart.Exit (pivotPositions)
open StencilPivotQueue (Pairs)
variable {d₀ : Bid} {S₀ S₁ : Labels} {B₀ : List Nat} {xs₁ : Pairs}

theorem agreeSlot (e : S₀ i=S₁ j) (xs : Pairs) : travel S₀ xs i=travel S₁ xs j := by
  induction xs generalizing S₀ S₁ with
  | nil => exact e
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    rw [travel,travel];exact ih (by rw [switchAll,switchAll,e])

theorem bankMove (b : Banks t u d₀ S₀ x)
    (keep : ∀i,key t u.n+2≤i → i<extent t u →
      (i<queueBase t u ∨ positions t u≤i) → y.index i=x.index i)
    (base : x.index (header t+1)≤y.index (header t+1)) :
    Banks t u d₀ S₀ y := by
  have low := archived t u.n
  have mark : PortChart.flags t u.n=archive t u.n+6 := rfl
  have queue : queueBase t u=PortChart.flags t u.n+count u := rfl
  have begin : positions t u=queueBase t u+2*(64*u.n) := rfl
  have endAt : extent t u=positions t u+count u := rfl
  refine ⟨b.tracked.move ?_ ?_,b.manifest.move ?_,Nat.le_trans b.room base⟩
  · intro i h;exact keep _ (by omega) (by omega) (by omega)
  · intro i h;exact keep _ (by omega) (by omega) (by omega)
  intro i l r;exact keep i (by omega) (by omega) (by omega)

theorem Fence.banks (p : Fence t u M A x y) (b : Banks t u d₀ S₀ x)
    (room : extent t u≤A) (lo : queueBase t u≤M) (hi : M+physical u.n≤positions t u) :
    Banks t u d₀ S₀ y :=
  bankMove b (fun _ k l z=>p.keep _ k (by omega) (by omega)) p.alloc

variable [Field F]
theorem routedBanks (p : Reroll.Routed t u x y mat T) (b : Banks t u d₀ S₀ x)
    (lo : extent t u≤T) : Banks t u d₀ S₀ y := by
  have a := p.grown
  have c := b.room
  exact bankMove b (fun _ k l _=>p.keep _ (by omega) (by omega) (by omega)) (by omega)

open PortChart.Exit (Harvest)
open ParityPeelMixed (pad program)
open PortReplayRun (Spool)
open Reroll (Supply Routed)
open StencilPivotQueue (Pairs)
open StencilClipSpec (agrees)
open ForestLine.Executable (Proposal)
open PortChart.Exit (Annotated rack)
variable {h : Harvest F P} {N₀ : List Nat}
   {v : PortPrefix.Book F P} {r₀ : PortRoster.Roster} {xs₀ : Pairs}
   {resume Y : Nat} {w : Ctrl F P}
variable [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
    {sc : Scalars P}

theorem identify (a : h.Contact sc u)
    (rp : (xs₀.map Prod.fst).Perm (h.board.X++h.board.C))
    (cp : (xs₀.map Prod.snd).Perm (h.board.Y++h.board.T)) :
    Identifies u (travel (initialLabels u h.board.B) xs₀) h.board.B' := by
  intro j m
  have le : j<grand u := by unfold grand;omega
  have mj : 2*j∈h.board.B++h.board.N :=
    a.phase.base.armed.ready.table.part.subset
      (PortChart.Exit.bothEnds (PortLaunch.fullPair a.phase.even le)).1
  have init : initialLabels u h.board.B j=Logical.initial h.board.src (2*j) := by
    have d := a.annotation.layoutAll
    have eq : 2*j∈h.board.B ↔ 2*j∈h.board.src := by
      simp only [Proposal.src,Proposal.beforeRows,List.nodup_append,List.mem_append] at mj d ⊢
      grind
    simp only [initialLabels,Logical.initial,eq]
  rw [agreeSlot init]
  change (pivotPositions h.board xs₀ (2*j)).row=true ↔ _
  rw [a.evenRowAt rp cp le,decide_eq_true_eq]

def pivotReset (t : Table) := Reroll.reboot t ;;ₚ relabel t
def pivotFee (t : Table) (n g : Nat) := Reroll.amount t n+labelFee n g

theorem resetRun (legal : u.Legal) (a : h.Contact sc u)
    (room : ∀i∈h.board.src++(h.board.beforeCols++h.board.T),i<physical u.n)
    (installed : agrees (h.board.installed h.board.matching) (eval s) h.board.src
      (h.board.beforeCols++h.board.T))
    (ret : PortRawPath.Returned t u d₀ (initialLabels u h.board.B) B₀ N₀ v s x r₀
      (h.board.X++h.board.C) (h.board.Y++h.board.T) xs₀ resume y)
    (sp : Spool t u y xs₀) (input : Supply t u y (rack h.board).rows (rack h.board).cols T X Y V) :
    ∃ z,Runs sc u (pivotReset t) y z (pivotFee t u.n (count u)) ∧
      (∃ w,Routed t u y w (freshMatrix h) T ∧ Labelled t u w z) ∧
      Banks t u d₀ (initialLabels u h.board.B') z ∧ Live t u (FiveStore.initial (freshMatrix h)) z := by
  obtain ⟨w,p,r⟩ := rawRoute legal a room installed ret sp input
  have b := routedBanks r ret.current.banks (by have := (orderBound legal t).2.2;have := input.lower;omega)
  obtain ⟨z,q,l,f⟩ := relabelRun sc r.live b
  exact ⟨z,p.seq q,⟨w,r,l⟩,l.banks b (identify a ret.rows ret.cols),f⟩

#print axioms identify
#print axioms resetRun
end Polish
end PortGauge
