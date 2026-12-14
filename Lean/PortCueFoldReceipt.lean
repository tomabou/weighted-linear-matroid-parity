import PortCueFoldReady

/-! Mark the just-observed scan receipt through exact creation and
both-axis removal of all absorbed donors. Editing a reservation's
event tag does not spend its still-empty sweep job slot. -/
namespace PortCue
open Lean.Grind ParityCode ParityPrice
open PortBill (physical lines)
open PortLedger (Record Valid created)
open PortFreshPairs (demand)
open PortPulseRetire (edge release retired)
open PortClip (Encounter pending issued released action)
open PortPrefix (Book)
open PortTrace (Schedule)
open FiveStore (Store)
open FiveStoreBudget (credit)
open ForestLine.Executable
open PortChart.Exit (Books)
open TensorBlocks (Table)
open PortPivot (Bid)
open PortRoster (Roster)
open PortChart (Labels)
open BoardCalendar (Log)

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4300000
set_option maxRecDepth 6800

variable {F P L : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {f : Frontline F P} {w : Books P}
  {v : Book F P} {s : Store F} {z₁ : Record} {op : FiveStore.Op F} {ds : List Nat}
  {N g R i j k p b γ : Nat} {a : PortPulse.Archive} {d : Bid} {S : Labels} {r : PortRoster.Roster}
  {q : Log F P} {A : L→Nat→F} {rs : List L} {E stock : List Nat} {t : Table} {x : Ctrl F P}

structure Invoiced (u : Input F P) (v : Book F P) (z : Record) where
  ledger : Schedule (lines u.m u.n) (physical u.n) v.log
  record : ledger.record=z
  slot : Window ledger

def Window.released (h : Schedule (lines u.m u.n) (physical u.n) v.log)
    (w : Window h) (valid : Valid (lines u.m u.n) z₁) (st : z₁.start=h.record.start)
    (up : created z₁=created h.record+1) (grow : PortBirth.Grow h.record z₁)
    (one : credit op=1) (room : edge h.record+ds.length≤edge z₁) :
    Invoiced u (retired (PortClip.append v op b) ds γ) z₁ := by
  have more : created h.record≤created z₁ := by omega
  let h' := PortBirth.rebind h valid st more grow
  let progress := PortBirth.issue h valid st up grow op one
  have free := PortPulseRetire.unspent h valid st up grow op one
  let out := release progress free ds room
  have r : Window h' := w.rebind valid st more grow
  have still : out.searches=h'.searches := rfl
  have same : out.record.out.length=h'.record.out.length := rfl
  exact ⟨out,rfl,r.stays out still same⟩

def invoicedFold (h : Encounter t u R d S v s x r q stock a sc A rs E f w i j)
    (prev : Invoiced u v (pending u a)) (one : credit (action s q f i j k p)=1) :
    Invoiced u (retired (PortClip.append v (action s q f i j k p) b) (released u f i j) γ)
      (issued u a f i j) := by
  obtain ⟨pay,up,route,cost⟩ := h.names.event h.phase h.clear h.hit h.same
  have bound := PortChart.Exit.Sweeper.Evict.arity f.mark ((f.desk.indexedFork i j).keys f.desk.s.g.block) (physical u.n)
  have space : edge prev.ledger.record+(released u f i j).length≤edge (issued u a f i j) := by
    rw [prev.record,cost]
    exact Nat.add_le_add_left bound _
  have grows : PortBirth.Grow prev.ledger.record (issued u a f i j) := prev.record.symm ▸ pay.grow
  have births : created (issued u a f i j)=created prev.ledger.record+1 := by
    have q := up
    unfold demand at q
    change created (issued u a f i j)+0 = created (pending u a)+0+1 at q
    rw [prev.record]
    omega
  have same : (issued u a f i j).start=prev.ledger.record.start := by rw [prev.record];rfl
  exact Window.released prev.ledger prev.slot pay.after same births grows one space

#print axioms Window.released
#print axioms invoicedFold
end PortCue
