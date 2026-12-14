import PortEpochReload
import PortChartGaugeReindex
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PortEpoch.Physical.Reader
open Lean.Grind ParityCode ParityPrice ParityMachine
open PortChart hiding physical
open PortBill (physical)
open PeelArray (Block)
open PortChart.Exit (Harvest)
open ParityBud (ends)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P}
  {i j k r N n A B T R g q p : Nat} {L M : List Nat}

open PortChart.Replay (hop)
open PortController (grand)
open ForestLine.Executable (Desk)
open PortEpoch.Physical.Sparse
open PortArm (slot owner pointer Directory)
variable {a : Desk F P}

open PortChart.Exit (Books)
variable {w : Books P} {S U V J : Nat} {lst ks : List Nat}

open PortGauge.Trim.Yard.Files (Home rootCell links)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortScanArena (Arena mark)
open PortRefresh (Plan)
open PortScrub (atStep atRun Step)
open StencilPort (header)
open PortFreshBank (Space)
open PortChart.Replay (Untouched)
open PortRoster (Roster)
open ParityPriceDigits (count)
variable {h : Harvest F P} {t : TensorBlocks.Table} {rr : Roster}
  {f past : Nat→Nat} {s : FiveStore.Store F} {routes : Nat→List Nat} {storage : Nat→Nat→List Nat}

open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files.Repair (Authority)
open PortGauge.Trim.Yard.Files (priceAt masks)
open PortGauge.Reroll (control)


open PortChart.Exit (Library signedNotes indexWords)
open PortOwnerView (View)
variable {d₀ : Desk F P} {ds : Nat→Option Nat}

open PortGauge.Trim.Yard.Files (Stage zeroCell)
open PortGauge.Trim.Yard (roof)
open PortGauge.Trim.Yard.Files.Repair (Preserved rearm rearmFee)
open PortSeat (Hooks Locator)
open PortShadow (Only Signed base)
open PortChart.Exit.Reopen (bud)
open PortStrips (Board)
open PortGauge.Reroll (controlEq)

namespace Clean
open PortRoster (Finger Encoded Shows)
open PortGauge.Reroll (Maps Rebuilt chart)
open PortFreshBank (top)
variable {U₁ U₂ : List Nat}


def project (N : Nat) (L : List Nat) (i : Nat) := if i∈L then i else N

/-- Only queue columns and the reserved scratch words may be overwritten. -/
structure Wins (x y : Ctrl F P) (p k : Nat) : Prop where
  ix : ∀j,j<10 ∨ 25<j → j<p ∨ p+k≤j → y.index j=x.index j
  fm : y.field=x.field
  vm : y.value=x.value
  rm : y.result=x.result

structure Place (t : TensorBlocks.Table) (u : Input F P) (y : Ctrl F P)
    (L : List Nat) (i : Nat) : Prop where
  left : y.index 10=queueBase t u+i
  zero : y.index 11=0
  memory : y.index 12=extent t u+i
  cursor : y.index 15=i
  dim : y.index (header t)=physical u.n
  row : y.index 24=queueBase t u
  col : y.index 25=queueBase t u
  raw : ∀j,j<i → y.index (queueBase t u+j)=project (physical u.n) L j

def decideCell (t : TensorBlocks.Table) :=
  fork (.le 18 11) (block [.save 10 (header t)]) (block [.save 10 15])

def cell (t : TensorBlocks.Table) :=
  block [.get 18 12] ;;ₚ decideCell t ;;ₚ block [.inc 10,.inc 12,.inc 15]

theorem cellRun (lay : 128≤header t) (base : 128≤queueBase t u)
    (all : Shows (physical u.n) rr false U₁ U₂) (enc : PortRoster.Encoded t u rr x)
    (e : Place t u x (U₁++U₂) i) (hi : i<physical u.n) :
    ∃y,Runs sc u (cell t) x y 8 ∧ Wins x y (queueBase t u+i) 1 ∧
      Place t u y (U₁++U₂) (i+1) := by
  let p:=queueBase t u+i
  have low : 128≤p := by unfold p;omega
  let a := setI x 18 (x.index (extent t u+i))
  have run : Runs sc u (block [.get 18 12]) x a 1 := by
    have w := straight sc u x [.get 18 12]
    simp only [after,act,e.memory] at w
    exact w
  have bit : test a (.le 18 11) ↔ i∉U₁++U₂ := by
    unfold a
    rw [test,set_eq,set_ne _ _ (by decide),e.zero,Nat.le_zero,
      PortFreshBank.idle all enc hi]
  let b := setI a p (project (physical u.n) (U₁++U₂) i)
  have save : Runs sc u (decideCell t) a b 4 := by
    by_cases h : i∈U₁++U₂
    · have g:=straight sc u a [.save 10 15]
      have d:after sc a [.save 10 15]=b:=by
        unfold b a p
        simp only [after,act,set_ne _ _ (show 10≠18 by decide),
          set_ne _ _ (show 15≠18 by decide),e.left,e.cursor,project,if_pos h]
      rw [d] at g
      exact (Runs.no (fun z=>bit.mp z h) g _).mono (by decide)
    have g:=straight sc u a [.save 10 (header t)]
    have d:after sc a [.save 10 (header t)]=b:=by
      unfold b a p
      simp only [after,act,set_ne _ _ (show 10≠18 by decide),
        set_ne _ _ (show header t≠18 by omega),e.left,e.dim,project,if_neg h]
    rw [d] at g
    exact (Runs.yes (bit.mpr h) g _).mono (by change 1+1≤4; decide)
  let y:=setI (setI (setI b 10 (p+1)) 12 (extent t u+i+1)) 15 (i+1)
  have last : Runs sc u (block [.inc 10,.inc 12,.inc 15]) b y 3:=by
    have g:=straight sc u b [.inc 10,.inc 12,.inc 15]
    have d:after sc b [.inc 10,.inc 12,.inc 15]=y:=by
      unfold y b a
      simp only [after,act,set_ne _ _ (show 12≠10 by decide),set_ne _ _ (show 15≠10 by decide),
        set_ne _ _ (show 15≠12 by decide),set_ne _ _ (show 10≠p by omega),set_ne _ _ (show 12≠p by omega),
        set_ne _ _ (show 15≠p by omega),set_ne _ _ (show 10≠18 by decide),set_ne _ _ (show 12≠18 by decide),
        set_ne _ _ (show 15≠18 by decide),e.left,e.memory,e.cursor]
      rfl
    rw [d] at g
    exact g
  have fix (j : Nat) (k : j≠p) (a₀:j≠10) (a₁:j≠12) (a₂:j≠15) (a₃:j≠18) :
      y.index j=x.index j:=by
    unfold y b a; simp only [set_ne _ _ k,set_ne _ _ a₀,set_ne _ _ a₁,set_ne _ _ a₂,set_ne _ _ a₃]
  refine ⟨_,(run.seq (save.seq last)).mono (by decide),⟨fun j h k=>fix j (by unfold p;omega)
    (by omega) (by omega) (by omega) (by omega),rfl,rfl,rfl⟩,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold y; rw [set_ne _ _ (by decide),set_ne _ _ (by decide),set_eq];rfl
  · exact (fix _ (by omega) (by decide) (by decide) (by decide) (by decide)).trans e.zero
  · unfold y; rw [set_ne _ _ (by decide),set_eq];rfl
  · unfold y; rw [set_eq]
  · have fit : header t<queueBase t u := by
      unfold queueBase flags archive;omega
    exact (fix _ (by unfold p;omega) (by omega) (by omega) (by omega) (by omega)).trans e.dim
  · exact (fix _ (by omega) (by decide) (by decide) (by decide) (by decide)).trans e.row
  · exact (fix _ (by omega) (by decide) (by decide) (by decide) (by decide)).trans e.col
  intro j bound
  by_cases end₀ : j=i
  · subst j; unfold y b p;rw [set_ne _ _ (by omega),set_ne _ _ (by omega),set_ne _ _ (by omega),set_eq]
  exact (fix _ (by unfold p;omega) (by omega) (by omega) (by omega) (by omega)).trans (e.raw _ (by omega))

#print axioms cellRun
end Clean
end PortEpoch.Physical.Reader

