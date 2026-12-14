import PortDiscoveryWake
import PortOuterExtend

/-! The physically executed first discovery completes its pending
receipt. The second scan opens exactly one new receipt with unchanged
fresh-name stock. A zero-time first choice is a legal chronological
step, not a fabricated positive clock. -/
namespace PortRisenCalendar
open Lean.Grind ParityCode ParityPrice ParityRectRun PortPrefix
open PortBill (physical lines)
open PortPulse (Archive Names pause waiting book parent_count roots_snoc)
open PortClip (Risen risingDesk risingBook Linked noted pending)
open PortPriorityWitness (Seen)
open PortPriorityDecode (Captured)
open PortDiscoveryWake (Lit)
open PortOuterExtend (Growth)
open PortLedger (Record Valid UniqueIn)
open PortScanRecovered (pool)
open PortZeroBill (note log)
open PortOuterDebit (put)
open BoardCalendar (Sample History)
open PortFreshPairs (demand)
open PortFreshLog (Stock)
open FiveScanOuter (Step)
open TensorBlocks (Table)
open PortChart (Job)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6500

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {t : Table} {D : Job F P} {price : PortChart.Cmd} {z x y : Ctrl F P}
  {prior : PortRosterBootPC.Ready t price D z} {δ : Lex P} {i j : Nat}

theorem nextGrowth {f : ForestLine.Executable.Frontline F P} {a : Archive} (h : Names (lines D.u.m D.u.n) f a) :
    Growth (lines D.u.m D.u.n) (noted D.u a) (pending D.u a) PortLedger.Event.idle := by
  apply Growth.extend (d:=noted D.u a) h.ready pause rfl rfl rfl
  unfold noted waiting
  rw [parent_count,parent_count,roots_snoc]
  rw [show pause.create=[] from rfl,List.append_nil]
  exact Nat.le_refl _

theorem sameStock (g : Nat) (a : Archive) : demand (waiting g a.calls)=demand (book g a.calls) := by
  change (PortPulse.roots (a.calls++[pause])).length+0+0=(PortPulse.roots a.calls).length+0+0
  rw [roots_snoc,show pause.create=[] from rfl,List.append_nil]

theorem exactStep {a b : Sample F P} {sc : Scalars P}
    (nn : 0≤δ) (tm : a.timed sc=some δ) (h : History sc (a.s.tick δ) b.s) :
    Step a.shot b.shot := by
  have rel := h.flat
  refine ⟨rel.1,δ,nn,Sample.receipt tm,?_⟩
  intro i aIn bIn
  exact rel.2 _ (a.perm.mem_iff.mp aIn) (b.perm.mem_iff.mp bIn)

def nextSample (h : Risen prior δ x y i j) (cap : Option (Lex P)) (rs cs : List Nat)
    (rows : rs.Perm (risingDesk prior δ i j).desk.shelf.rows)
    (cols : cs.Perm (risingDesk prior δ i j).desk.shelf.cols) : Sample F P :=
  ⟨risingDesk prior δ i j,cap,rs,cs,rows,cols,h.circuit.session.armed.ready.live.sparse⟩

theorem ray (c : Captured prior δ x i j) (h : Risen prior δ x y i j)
    {cap : Option (Lex P)} {rs cs : List Nat} {rows cols} :
    Step (note prior).shot (nextSample h cap rs cs rows cols).shot := by
  have seen := c.seen
  have nn : 0≤δ := seen.date.elim (fun e=>e.symm ▸ Std.le_refl 0)
    (fun pos=>Std.le_of_lt pos.1)
  exact exactStep nn seen.timed h.history

structure Second (prior : PortRosterBootPC.Ready t price D z) (δ : Lex P) (i j : Nat)
    (s : Sample F P) : Prop where
  exactLog : s.s=risingDesk prior δ i j
  chron : Step (note prior).shot s.shot
  schedule : Linked D.u (put (log prior) s.shot) (pending D.u (risingBook prior δ j))
  valid : Certified D.u.m D.u.n (put (log prior) s.shot)
  extended : Extends (log prior) (put (log prior) s.shot)
  grows : size (log prior)<size (put (log prior) s.shot)
  stock : Stock (physical D.u.n) (lines D.u.m D.u.n) (pending D.u (risingBook prior δ j)) s.s (pool z t D)

theorem prepare (c : Captured prior δ x i j) (h : Risen prior δ x y i j)
    (cap : Option (Lex P)) (rs cs : List Nat) (rows cols) :
    Second prior δ i j (nextSample h cap rs cs rows cols) := by
  let s := nextSample h cap rs cs rows cols
  obtain ⟨ledger,eq⟩ := h.circuit.linked
  let grow : Growth (lines D.u.m D.u.n) ledger.record (pending D.u (risingBook prior δ j)) .idle := by
    rw [eq]
    exact nextGrowth h.circuit.names
  have axes : ∀ a∈[(note prior).shot]++[s.shot],UniqueIn a.task.xs (List.range (physical D.u.n)) := by
    intro a ma
    rcases List.mem_cons.mp ma with rfl|ma
    · exact (PortLaunch.canonicalAxes D).1
    obtain rfl := List.mem_singleton.mp ma
    refine ⟨s.perm.nodup_iff.mpr s.sparse.1,?_⟩
    intro l hi
    exact List.mem_range.mpr (h.circuit.prepared.loaded.stock.high _ (s.perm.mem_iff.mp hi))
  have chrono : Step (note prior).shot s.shot := ray c h
  have chain : FiveScanOuter.Chain Step ([(note prior).shot]++[s.shot]) := ⟨chrono,True.intro⟩
  have cert : Certified D.u.m D.u.n (log prior) := (PortZeroBill.saved prior).1
  let schedule := PortOuterExtend.schedule ledger grow s.shot [(note prior).shot] rfl axes chain
  obtain ⟨valid,ext,advance⟩ := PortOuterExtend.extend ledger grow s.shot [(note prior).shot] rfl axes chain cert
  have stock := h.circuit.prepared.loaded.stock
  refine ⟨rfl,chrono,⟨schedule,rfl⟩,valid,ext,advance,⟨stock.toReady,?_⟩⟩
  rw [pending,sameStock]
  exact stock.account

#print axioms exactStep
#print axioms prepare
end PortRisenCalendar
