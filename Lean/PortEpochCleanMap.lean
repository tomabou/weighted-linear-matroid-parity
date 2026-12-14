import PortEpochCleanScan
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


def build (t : TensorBlocks.Table) :=
  scan t ;;ₚ block [.save 10 106,.inc 10,.save 10 107]

theorem buildRun (sc : Scalars P) (wide : 128≤header t)
    (lay : PortRoster.Layout t u x) (all : Shows (physical u.n) rr false U₁ U₂)
    (enc : PortRoster.Encoded t u rr x) :
    ∃y,Runs sc u (build t) x y (55*physical u.n+31) ∧
      Wins x y (queueBase t u) (physical u.n+2) ∧
      Maps y (physical u.n) (project (physical u.n) (U₁++U₂)) (project (physical u.n) (U₁++U₂)) ∧
      y.index (queueBase t u+physical u.n)=x.index 106 ∧
      y.index (queueBase t u+physical u.n+1)=x.index 107 := by
  obtain ⟨z,p,f,g⟩:=scanRun sc wide lay all enc
  have hi : 128≤queueBase t u := by unfold queueBase flags archive;omega
  let I:=queueBase t u+physical u.n
  have lo : 128≤I:=by unfold I;omega
  let y:=setI (setI (setI z I (z.index 106)) 10 (I+1)) (I+1) (z.index 107)
  have q:=straight sc u z [.save 10 106,.inc 10,.save 10 107]
  have eq : after sc z [.save 10 106,.inc 10,.save 10 107]=y := by
    have pos : z.index 10=I:=g.left
    simp only [after,act,pos,set_ne _ _ (show 10≠I by omega),
      set_ne _ _ (show 107≠10 by decide),set_ne _ _ (show 107≠I by omega),set_eq]
    rfl
  rw [eq] at q
  have keep (i : Nat) (a:i≠10) (b:i≠I) (c:i≠I+1) : y.index i=z.index i:=by
    unfold y;rw [set_ne _ _ c,set_ne _ _ a,set_ne _ _ b]
  have w : Wins z y I 2:=⟨fun i h k=>keep i (by omega) (by omega) (by omega),rfl,rfl,rfl⟩
  have l : y.index 24=queueBase t u:=(keep _ (by decide) (by omega) (by omega)).trans g.row
  have r : y.index 25=queueBase t u:=(keep _ (by decide) (by omega) (by omega)).trans g.col
  have a (i : Nat) (h:i<physical u.n) :
      y.index (queueBase t u+i)=project (physical u.n) (U₁++U₂) i:=
    (keep _ (by omega) (by unfold I;omega) (by unfold I;omega)).trans (g.raw _ h)
  refine ⟨y,(p.seq q).mono (by change _+3≤_;omega),f.thenDo w (Nat.le_refl _),
    ⟨by omega,by omega,by rw [l];exact a,by rw [r];exact a⟩,?_,?_⟩
  · change y.index I=_
    unfold y;rw [set_ne _ _ (by omega),set_ne _ _ (by omega),set_eq]
    exact f.ix _ (by decide) (by omega)
  change y.index (I+1)=_
  unfold y;rw [set_eq]
  exact f.ix _ (by decide) (by omega)

#print axioms buildRun
end Clean
end PortEpoch.Physical.Reader

