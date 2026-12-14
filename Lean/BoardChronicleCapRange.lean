import BoardChronicleCapStock
namespace PortEpoch.Later
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical Word
open PortChart.Exit
open PortBill (physical)
open ForestLine.Executable (Desk)
open TensorBlocks (Table)
open PortRoster (Roster)
open PortPivot (Bid)
open PortPrefix (Book)
open FiveStore (Store)
open PortChart.Exit.RoundState.Rotor (Sheet Ready)
open PortChart.Exit.SignedSweep (populateVia populatedVia Flags)
open PortChart.Exit.Sweeper (Realized)
open PortOwnerView (View)
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {V : Book F P} {t : Table} {x : Ctrl F P}


open PortChart.Exit.SignedSweep (ring ringFee Pulse)
open PortChart.Exit.RoundState.Rotor (Tracked)
open PortOuterDebit (put)
open BoardCalendar (Sample Log)
open ParityGuard (Closed)
open ParityPrice (Lex)
open PortChart.Exit.Reopen (bud)
variable {y z : Ctrl F P} {δ : Lex P} {e : Store F} {D : Job F P}
  {d : PortLedger.Record} {g : Awake t sc u V x}

open StencilPort (header)
open PortChart.Exit.SignedSweep (Observed runView)
open PortCue (sweptBook)
open PortOwnerView (reshape)
variable {label : Nat→Nat}

open PortChart.Exit.Chronicle (Cash Tail Journal)
open PortPrefix (Extends size diff spent)
open RoundState.Rotor (Debit)
variable {l:Log F P} {pts:List (Sample F P)}


open Selection (Owned Index)
open PortOwnerView (Fence Cached)
open PortGauge.Reroll (control controlEq)
open PortGauge.Trim.Yard (roof fence gap endBox facts vault)
open PortGauge.Trim.Yard.Files (zeroCell priceAt)
open PortEpoch.Physical.Reader.Clean (Available stripe Dense)
open PortFreshBank (Stored Loaded)
variable {xs:List Nat}

open PortChart.Exit.Chronicle (tileRequest dust AllChildren AllSeats Finished)
open PortChart.Exit.Station (forgetKey)
open PortController (grand)
open Physical.Reader (Valid)
open Selection (Secure)
variable {i k:Nat} {o:Ctrl F P} {ys:List Nat} {p:Pocket F P} {E:PortLedger.Record}
  {q:AwakeToll g y z e δ}


open ForestLine.Executable (Shelf)
open PortFreshPairs (demand)

def remains (spent:Bool) (i:Nat) (ys:List Nat) := if spent then ys else i::ys

theorem Numbered.stock (h:Numbered q l o d i ys k p E)
    (prior:Secure g d label pts l (i::ys)) :
    PortFreshLog.Stock (physical u.n) (PortBill.lines u.m u.n) E p.result.log
        (remains p.result.spent i ys) ∧
      Range u p.result.front.desk p.result.book E (remains p.result.spent i ys) := by
  have sub:g.X.pre.line.desk.shelf.axes⊆g.X.line.desk.shelf.axes:=by
    change (Sweeper.sweep g.X.line).desk.shelf.axes ⊆ _
    exact fun _ m=>q.scan.path.structural.2.2.2.1 ▸ m
  have ax:Range u (q.timer l).s.desk g.X.book d (i::ys):=
    prior.limit.subset sub (fun _ m=>m) rfl
  have tally:demand E+(remains p.result.spent i ys).length=PortFreshPairs.quota (PortBill.lines u.m u.n):=by
    rw [h.future]
    have size:=h.queue.stock.account
    cases p.result.spent <;> simp [remains] at size ⊢ <;> omega
  have after:p.result.book.cs=if p.result.spent then Desk.spare (g.X.book.cs.erase k)::g.X.book.cs.erase k
    else g.X.book.cs.erase k:=h.release.indexed.labels
  obtain ⟨z₀,sub₀,case₀⟩:=h.release.stump q.hit.event rfl
  have fresh:=sub₀.queue h.queue.stock.toReady
  have count:=h.emission
  rcases case₀ with ⟨off,book⟩|⟨on,c,book⟩
  · rw [off] at count after tally ⊢
    simp only [Bool.false_eq_true,ite_false,Bool.toNat] at count after
    change _ ∧ Range u p.result.log.desk p.result.book E (i::ys)
    rw [book]
    exact ⟨⟨fresh,tally⟩,ax.subset sub₀.axes (by rw [after];exact List.erase_subset) count⟩
  rw [on] at count after tally ⊢
  simp only [ite_true,Bool.toNat] at count after
  change _ ∧ Range u p.result.log.desk p.result.book E ys
  rw [book]
  refine ⟨⟨fresh.fold c,tally⟩,ax.pop ?_ ?_ count⟩
  · intro j mj
    rcases (Shelf.axisRead (s:=z₀.desk.shelf) (d:=z₀.desk.tag c (2*i) (2*i+1))).mp mj with m|m
    · exact .inl (sub₀.axes m)
    exact .inr m.2
  intro j mj
  rw [after,List.mem_cons] at mj
  rcases mj with rfl|m
  · exact .inr (boundSpare (fun _ r=>Desk.spareGt (List.erase_subset r)))
  exact .inl (List.erase_subset m)

#print axioms Numbered.stock
end PortEpoch.Later

