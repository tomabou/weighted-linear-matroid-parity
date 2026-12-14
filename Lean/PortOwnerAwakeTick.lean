import PortOwnerAwakeNet
import PortChartGaugeRisePark
import PortChartGaugeRiseTransfer
/-! No writes for an alias conversion after a physical capped step. Exactly the old cut list, links, all active prices and all active charges are retained. -/
namespace PortOwnerView
open Lean.Grind ParityCode ParityPrice ParityMachine
open ForestLine.Executable (Book Desk Frontline Shelf)
open PortChart.Exit (Books Network)
open PortBill (physical)
open TensorBlocks (Table)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {R N k i j l : Nat}
  {a d a₁ d₁ : Desk F P} {ms ds ms₁ ds₁ : Nat→Option Nat} {x y : Ctrl F P}
  {w v : Books P}


open PortGauge.Trim.Yard
open PortGauge.Trim.Yard.Files
open PortGauge.Trim.Yard.Files.Repair (Ready Progress)
open PortShadow (Signed)
open PortSignedCap (beforeContact)
variable {s : FiveStore.Store F} {r : PortRoster.Roster} {f past : Nat→Nat}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
    {δ : Lex P}

theorem AwakeView.ready (e : AwakeView a d ms ds) (net : Network u a ms w)
    (b : Ready t u R y s r (w.tick d ds δ) (d.bump δ) ds f past) :
    Ready t u R y s r (w.tick a ms δ) (d.bump δ) ds f past := by
  refine b.updated (fun _ _=>rfl) b.plan b.live b.tags ⟨rfl,fun _ _=>⟨rfl,rfl⟩⟩ ?_
  intro j mj
  exact (b.bank.data j mj).fee.trans (e.charge net mj)

theorem AwakeView.signed (e : AwakeView a d ms ds)
    (b : Signed N R y (d.bump δ) (w.tick d ds δ)) :
    Signed N R y (d.bump δ) (w.tick a ms δ) := by
  intro i mi
  have h : i∈d.shelf.axes := mi
  rw [e.shelf] at h
  exact (b i mi).trans (e.price h)

theorem AwakeView.advanced (e : AwakeView a d ms ds) (net : Network u a ms w)
    (z : Progress t u R x y s r w d ds f past δ) :
    Ready t u R y s r (w.tick a ms δ) (d.bump δ) ds f past ∧
    Signed u.n R y (d.bump δ) (w.tick a ms δ) ∧
    y.index 87=(if beforeContact x w a ms then 1 else 0) ∧
    ∀k,w.winner a ms=some k →
      y.index (zeroCell R (physical u.n))=priceAt (vault u.n R) f k ∧
      y.index (priceAt (vault u.n R) f k+2)=k := by
  refine ⟨e.ready net z.ready,e.signed z.signed,?_,?_⟩
  · rw [z.branch,beforeContact,beforeContact,e.cap net]
  · rw [←e.winner net]
    exact z.pointer

#print axioms AwakeView.advanced

end PortOwnerView

