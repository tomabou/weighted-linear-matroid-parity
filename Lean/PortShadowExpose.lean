import PortShadowExtract
import PortShadowScore
import PortChartGaugeGenerated
/-! A single linear reactivation sweep after the original gauge pass. -/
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

def expose (t : Table) :=
  (((seek t ;;ₚ takeWord 11 12) ;;ₚ takeWord 1 13) ;;ₚ block [.inc 12,.inc 12]) ;;ₚ extractScores

theorem queueBelow (legal : u.Legal) (b : Last t u h p₀ x) :
    p₀.U+2*physical u.n≤p₀.B ∧ p₀.U+2*physical u.n≤p₀.S := by
  have low := b.place.lowerZone legal
  have order := b.place.order
  have paid := b.place.paid
  have size := b.place.safe
  have ku := b.place.queue
  have km := b.place.mask
  omega

theorem exposeRun (sc : Scalars P) (legal : u.Legal) (m : Last t u h p₀ x)
    (dim : x.index 1=physical u.n) :
    ∃y,Runs sc u (expose t) x y (60*physical u.n+21) ∧
      Scored x y p₀.S p₀.U (physical u.n) := by
  have low : 49≤control t u.n := by
    have := StencilPivotWindow.ceiling t
    rw [controlEq];omega
  obtain ⟨v,j,e,atZ,_⟩ := seekRun sc t u dim
  obtain ⟨b,k,g,a,src,_⟩ := takeWordRun sc u 12 11 (by decide) atZ low
  obtain ⟨q,l,f,_,dst,kept⟩ := takeWordRun sc u 13 1 (by decide) a (by omega)
  have first : q.index 12=p₀.S :=
    (kept _ (by decide) (by decide)).trans (src.trans
      ((e.same _ (by omega)).trans m.ctrl.cache))
  have second : q.index 13=p₀.U := by
    rw [dst,g.same _ (by omega),e.same _ (by omega)]
    exact m.ctrl.queue
  have p := PortGauge.Reroll.Same.link (PortGauge.Reroll.Same.link e g) f
  let z := after sc q [.inc 12,.inc 12]
  have o : Untouched x z 10 36 :=
    ⟨fun i lo=>(set_ne _ _ (by omega)).trans ((set_ne _ _ (by omega)).trans
      (p.same i (by omega))),p.field,p.val,p.res⟩
  have base : z.index 12=Cache.lower p₀.S 0 := by
    change q.index 12+1+1=_
    rw [first];rfl
  obtain ⟨y,d,c⟩ := extractScoresRun sc u ((o.same 1 (by decide)).trans dim)
    base (show z.index 13=p₀.U from second) (queueBelow legal m).2
  exact ⟨y,((((j.seq k).seq l).seq (straight sc u q [.inc 12,.inc 12])).seq d).mono
    (by unfold PortGauge.Reroll.seekFee; simp only [List.length_cons,List.length_nil]; omega),c.prepend o⟩

def reopened (u : Input F P) (h : Harvest F P) (routes : Nat→List Nat) :=
  PortChart.Exit.Reopen.stage u (Heritage.post h routes) (reserve h.board)
    h.front.desk.s.origin (Heritage.nextRoutes h routes)

theorem Scored.prices (b : Trim.Closed t u d₀ h p₀ routes x s₀)
    (layer : Layer (physical u.n) p₀.S p₀.D h x)
    (c : Scored x y p₀.S p₀.U (physical u.n)) :
    PortRefresh.Prices t u y (reopened u h routes).desk := by
  intro i old
  change i∈(Heritage.post h routes).axes at old
  have low := b.scene.size _ old
  rw [postAxes] at old
  rw [←b.last.place.queue,c.read i low]
  change -PortGauge.Deck.value x (Cache.lower p₀.S i)=_
  rw [layer i low,b.last.signed _ old]
  change -(_ - _)=(reserve h.board).p i-Spine.depths (reserve h.board) i
  grind only

#print axioms queueBelow
#print axioms exposeRun
#print axioms Scored.prices

end PortShadow
