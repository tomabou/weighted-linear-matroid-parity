import PortShadowLast
/-! Restore the live chart after a physical augmentation without
losing replayable mask tables, immutable signed source or matrix. -/
namespace PortShadow
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open ForestLine.Executable (Desk Frontline Book)
open PortArm (owner slot Directory)
open PortArm.Donor (Tagged)
open PortRoster.Stem (encode)
open PortChart.Exit (Books velocity)
open PortScanArena (mark Arena)
open PortChart.Replay (Untouched hop hopRun jumped)
open PortScrub (Start atStep atRun roles tags)
open PortClockShift (code)
open PortDeadlineMerge (key)
open PortLaunch.Records (ptr)
open ParityGuard (Role)
open ParityPrice (Lex)
set_option maxHeartbeats 1400000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E H J K L M N R S T U V W X Y Z : Nat}
  {f : Frontline F P} {w : Books P} {s : Book P} {δ : Lex P}
  {a : Desk F P} {tag : Nat→Option Nat}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P}
open PortGauge
open PortGauge.Trim (Last Region)
open PortGauge.Reroll (seek seekRun takeWord takeWordRun control controlEq)
open PortChart.Exit (Harvest rack reserve)
open PortChart.Exit.Reopen.Gauge
variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
variable {h : Harvest F P} {p₀ : Region} {routes : Nat→List Nat}
variable {d₀ : PortPivot.Bid} {s₀ : FiveStore.Store F}

theorem flatAxes (g : Tray F) (w : Books P) (pick : Pick F) (ks : List Nat) :
    (traverse w pick g ks).axes=g.axes := by
  induction ks generalizing g with
  | nil => rfl
  | cons k ks ih =>
    change (traverse w pick (visit w pick g k) ks).axes=_
    rw [ih]
    unfold visit
    split
    · rfl
    · split
      · exact (runLayout _ _ _ _ _).axes
      · rfl

theorem postAxes (h : Harvest F P) (routes : Nat→List Nat) :
    (Heritage.post h routes).axes=(rack h.board).axes := by
  rw [Heritage.postEq,PortChart.Exit.Reopen.Gauge.sweep]
  exact flatAxes .. 

theorem Only.live (p : Only x y D N) (b : PortClip.Live t u s₀ x) :
    PortClip.Live t u s₀ y := by
  have hd := StencilPivotWindow.ceiling t
  have bound := StencilPivotWindow.bounds b
  change header t+8≤Deck.key t u.n ∧ Deck.key t u.n≤x.index (header t+1) at bound
  refine StencilPivotWindow.keep b ?_ (fun i _=>congrFun p.field i)
  intro i k
  change i<7 ∨ i=9 ∨ header t≤i ∧ i<Deck.key t u.n ∨ x.index (header t+1)≤i at k
  exact p.ix _ (by omega)

theorem closedAgain (p : Only x y p₀.old (physical u.n)) (legal : u.Legal)
    (m : Trim.Closed t u d₀ h p₀ routes x s₀)
    (apart : p₀.old+2*physical u.n≤p₀.B) : Trim.Closed t u d₀ h p₀ routes y s₀ := by
  have low := StencilPivotWindow.ceiling t
  have ctrl := controlEq t u.n
  have order := m.last.place.order
  have floor := Deck.floor t u.n
  have stamp := p.ix (header t+1) (by omega)
  have shield : Trim.Shield t u p₀ x y :=
    ⟨Nat.le_of_eq stamp.symm,fun _ l _ _=>p.ix _ (by omega),p.res⟩
  have st := m.scene
  refine ⟨⟨⟨st.gap.lo,st.gap.hi,by rw [stamp];exact st.gap.top⟩,
    p.live st.live,st.size,st.matrix,True.intro,
    ⟨(p.ix _ (by omega)).trans st.saved.cursor,(p.ix _ (by omega)).trans st.saved.stop⟩⟩,
    keepPost p m.last apart,m.linked.move ?_,shield.banks m.last.place legal m.banks,p.res.trans m.empty,m.few⟩
  intro i l _
  unfold Trim.Backup.base at l
  exact p.ix _ (by omega)

theorem reentryRun (sc : Scalars P) (legal : u.Legal)
    (m : Trim.Closed t u d₀ h p₀ routes x s₀)
    (apart : p₀.old+2*physical u.n≤p₀.B) :
    ∃y,Runs sc u (reentry t) x y (58*physical u.n+22) ∧ Only x y p₀.old (physical u.n) ∧
      Trim.Closed t u d₀ h p₀ routes y s₀ ∧
      ∀i∈(Heritage.post h routes).axes,key y (ptr p₀.old i)=(reserve h.board).p i := by
  obtain ⟨y,k,cp⟩ := resumeCopy sc m.last m.scene.live.live.factors.dim
  refine ⟨y,k,cp.toOnly,closedAgain cp.toOnly legal m apart,?_⟩
  rw [postAxes]
  apply copyAt cp m.last
  rw [←postAxes h routes]
  exact m.scene.size

#print axioms flatAxes
#print axioms postAxes
#print axioms Only.live
#print axioms closedAgain
#print axioms reentryRun

end PortShadow
