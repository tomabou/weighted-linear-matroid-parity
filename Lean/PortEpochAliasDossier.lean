import PortEpochOffer
import PortEpochLive
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Interpretation of the stored aliases at the dossier boundary. No
claim that the table contains old owner numbers is required. -/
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

open PortGauge.Trim.Yard.Files (Stage tag)
open PortStrips (Board)
open PortShadow (Signed)
open PortChart.Exit.Reopen (bud)

theorem boardVia (view : View h.front.desk d₀ h.front.mark ds)
    (b : Board t u R d₀ x) : Board t u R h.front.desk x := by
  refine ⟨b.pos,?_,?_,?_,?_,b.rows,b.cols⟩
  · rw [←view.shelf]; exact b.B
  · rw [←view.shelf]; exact b.D
  · rw [←view.shelf]; exact b.N
  · rw [←view.shelf]; exact b.E

theorem stageVia (a : h.Contact sc u) (view : View h.front.desk d₀ h.front.mark ds)
    (st : Stage x n R V h.ledger d₀ ds f past) :
    Stage x n R V h.ledger h.front.desk h.front.mark f past := by
  refine ⟨st.toHome,st.space,?_,?_,st.control,⟨st.pointer.low,?_⟩⟩
  · have := st.words
    unfold PortRole.Words at *
    rw [view.shelf,view.roles] at this
    exact this
  · rw [←view.shelf];exact st.bounded
  · intro i hi
    have mem : h.ledger.cs.reverse[i]∈h.ledger.cs := List.mem_reverse.mp (List.getElem_mem _)
    have first := (a.phase.base.escrow.toNetwork.axes mem).1
    rw [st.pointer.flagged i hi]
    unfold PortGauge.Trim.Yard.Files.tag
    rw [view.tags _ first]

theorem cashVia (sc : Scalars P) (view : View h.front.desk d₀ h.front.mark ds)
    (p : Plan t u R x rr d₀) (wide : 128≤header t)
    (old : Signed u.n R x d₀ h.ledger) :
    ∃y,Runs sc u (PortShadow.cash t) x y (486*physical u.n+88) ∧
      PortShadow.Only x y (PortShadow.base u.n R) (physical u.n) ∧
      ∀i∈h.board.beforeRows++h.board.beforeCols,
        PortGauge.Cache.raw y (PortShadow.base u.n R) i=
          ParityPivotDual.col h.board.beforeRows h.board.a i := by
  obtain ⟨y,j,m,col⟩ := PortShadow.cashRun sc p wide old
  rw [view.shelf] at col
  have e:=PortTwin.axes h
  refine ⟨y,j,m,?_⟩
  intro i im
  have mem := (e.1.append e.2).mem_iff.mpr im
  rw [col i mem]
  simp only [ParityPivotDual.col,e.1.mem_iff];rfl

#print axioms boardVia
#print axioms stageVia
#print axioms cashVia
end PortEpoch.Physical.Reader
