import PortShadowExpose
/-! Return both distinct scalar banks. The active front gets h=p-depth; all signed axes retain p separately. -/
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

theorem keepBefore (c : Only x y D (physical u.n)) (m : Last t u h p₀ x)
    (apart : D+2*physical u.n≤p₀.B) : Last t u h p₀ y := by
  have low := StencilPivotWindow.ceiling t
  have ctrl := controlEq t u.n
  have order := m.place.order
  have above := m.place.paid
  have span := m.place.endAt
  refine ⟨m.place,by rw [c.ix _ (by omega)];exact m.room,
    Trim.held m.ctrl (fun _ l _=>c.ix _ (by omega)),
    (c.ix _ (by omega)).trans m.old,
    Trim.rawMove m.raw (fun _ l _=>c.ix _ (by omega)),
    heldCards c apart (by omega) m.book (by omega),
    m.addr.move (fun _ l _=>c.ix _ (by omega)),?_⟩
  intro i im
  rw [←m.signed _ im,Cache.raw,Cache.raw,Deck.value,Deck.value,
    c.val _ (by omega),c.val _ (by omega)]

theorem closedBefore (p : Only x y D (physical u.n)) (legal : u.Legal)
    (m : Trim.Closed t u d₀ h p₀ routes x s₀)
    (apart : D+2*physical u.n≤p₀.B) : Trim.Closed t u d₀ h p₀ routes y s₀ := by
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
    keepBefore p m.last apart,m.linked.move ?_,shield.banks m.last.place legal m.banks,p.res.trans m.empty,m.few⟩
  intro i l _
  unfold Trim.Backup.base at l
  exact p.ix _ (by omega)

theorem Layer.before (a : Layer (physical u.n) p₀.S p₀.D h x) (m : Last t u h p₀ x)
    (c : Only x y D (physical u.n)) (apart : D+2*physical u.n≤p₀.B) :
    Layer (physical u.n) p₀.S p₀.D h y := by
  have ord := m.place.order
  have up := m.place.paid
  have safe := m.place.safe
  intro i l
  have e := a i l
  unfold Cache.raw Cache.lower Deck.value at *
  rw [c.val _ (by omega),c.val _ (by omega),c.val _ (by omega),c.val _ (by omega)]
  exact e

def dual (t : Table) := expose t ;;ₚ reentry t

structure Dual (t : Table) (u : Input F P) (d : PortPivot.Bid) (h : Harvest F P)
    (p : Region) (routes : Nat→List Nat) (x : Ctrl F P) (s : FiveStore.Store F) : Prop where
  closed : Trim.Closed t u d h p routes x s
  layer : Layer (physical u.n) p.S p.D h x
  signed : SignedAt x p.old (reopened u h routes).desk (reserve h.board)
  active : PortRefresh.Prices t u x (reopened u h routes).desk

theorem dualRun (sc : Scalars P) (legal : u.Legal)
    (m : Trim.Closed t u d₀ h p₀ routes x s₀)
    (layer : Layer (physical u.n) p₀.S p₀.D h x)
    (sep : p₀.U+2*physical u.n≤p₀.old) (apart : p₀.old+2*physical u.n≤p₀.B) :
    ∃y,Runs sc u (dual t) x y (118*physical u.n+43) ∧
      Dual t u d₀ h p₀ routes y s₀ ∧
      ∀i,i<10 ∨ 36<i → y.index i=x.index i := by
  obtain ⟨v,f,p⟩ := exposeRun sc legal m.last m.scene.live.live.factors.dim
  have off := (queueBelow legal m.last).1
  have closed := closedBefore p.toOnly legal m off
  obtain ⟨y,g,q,m',sig⟩ := reentryRun sc legal closed apart
  have layers := (layer.before m.last p.toOnly off).before closed.last q apart
  refine ⟨y,(f.seq g).mono (by omega),⟨m',layers,sig,?_⟩,fun i l=>(q.ix _ l).trans (p.ix _ l)⟩
  intro i im
  have b := m.scene.size i im
  refine Eq.trans ?_ (p.prices m layer i im)
  rw [←m.last.place.queue,key,key,q.val _ (by unfold ptr;omega),q.val _ (by unfold ptr;omega)]

#print axioms keepBefore
#print axioms closedBefore
#print axioms Layer.before
#print axioms dualRun

end PortShadow
