import BoardPageCostSum
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityBud ParityConnectGate ParityPeelPass
  ForestLine.Executable
open ForestLine (Touch)
open Reopen Reopen.Gauge Reopen.Gauge.Heritage Reopen.Gauge.Mixed
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7100
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w : Books P}
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {h : Harvest F P}
  {k l i j x y : Nat} {L : List Nat}

open PortPivot ParityLayout ParityBridge
namespace Harvest.Contact
local notation "B" => (reserve h.board)
local notation "A" => (h.restarted u routes)
variable (a : h.Contact sc u) (busy : h.Busy u)
  (p : Folios sc u h.front h.ledger routes) (both : Double h.front.desk.shelf h.ledger)
  (prior : Archive u h.front h.ledger routes storage)
  (mk : k∈h.board.new)
  (c : Child (reserve h.board) j k)
  (no : ¬ Slice.Lead (h.restarted u routes) (reserve h.board) k j)
  {disc : Disc} {m : Nat}



open Slice.Zone OldCross

theorem reimbursed (Q:Nat→Nat→Int) (t:Nat→Int) (es:List (Nat×Nat))
    (eq:cost Q es =price t (ends es)) (e:Nat×Nat) (me:e∈es)
    (strict:t e.1+t e.2<Q e.1 e.2) :
    ∃f∈es, Q f.1 f.2<t f.1+t f.2 := by
  apply Classical.byContradiction
  intro none
  have all:∀f∈es,t f.1+t f.2≤Q f.1 f.2:=
    fun f m=>Int.le_of_not_gt (fun lt=>none ⟨f,m,lt⟩)
  suffices ∀L, (∀f∈L,t f.1+t f.2≤Q f.1 f.2) →
      price t (ends L) ≤ cost Q L ∧ (e∈L→price t (ends L)<cost Q L) by
    exact Int.lt_irrefl _ (eq ▸ (this es all).2 me)
  intro L
  induction L with
  | nil => intro _;exact ⟨Int.le_refl 0,fun m=>False.elim (List.not_mem_nil m)⟩
  | cons f L ih =>
    intro bounds
    obtain ⟨lo,hi⟩ := ih (fun _ m=>bounds _ (List.mem_cons_of_mem _ m))
    have top := bounds _ List.mem_cons_self
    rw [ParityOptimal.head_price]
    change (t f.1+t f.2)+price t (ends L) ≤ Q f.1 f.2+cost Q L ∧
      (e∈f::L→(t f.1+t f.2)+price t (ends L)<Q f.1 f.2+cost Q L)
    refine ⟨by omega,fun m=>?_⟩
    rcases List.mem_cons.mp m with rfl|left
    · omega
    have := hi left
    omega

include a p both prior mk
theorem originalZone : ∃d, Slice.Zone sc u h.front h.ledger k d := by
  obtain ⟨d,V⟩ := Slice.scene a.phase.base (a.visitedFee mk).1 p
    ⟨a.cards.shape,a.cards.secure⟩ a.paid a.phase.even a.phase.free
  exact ⟨d,V.base,V.vault,V.even,a.phase.free,both,V.beam,V.quiet,V.slot,
    fun l ml i mi on=>(prior.real l ml i mi on).witness⟩

include busy c no
theorem coverBefore : AllUnder u h.ledger k := by
  intro i real on
  have mt := (a.visitedFee mk).1
  obtain ⟨l,d,inside⟩ := a.noBare busy p both prior mk c no real
    ((linesContact a mt real).trans on)
  exact ⟨l,(childrenContact a mt).mp d,
    (linesContact a (a.annotation.rosterOrder.subset d.key) real).symm.trans inside⟩
end Harvest.Contact

#print axioms Harvest.Contact.coverBefore
end PortChart.Exit
