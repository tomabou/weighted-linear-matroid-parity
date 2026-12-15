import WordRoll
import WordSalaryCarry
namespace WordRoll
open Lean.Grind ParityCode ParityPrice ParityBud ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Packed (previous old back onReal maskBack renew)
open WordRelative.Source Reopen Reopen.Gauge WordOrbit.Address
open WordRAM.Native.Low32.Salary.Carry (turns)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {H : Harvest F P} {routes : Nat→List Nat}
  {i j k d n : Nat} {w : Books P} {e : Step}
  {T : TensorBlocks.Table} {c : Cursor sc u}

def trades (H : Harvest F P) (u : Input F P) :=
  (List.range (grand u)).filter fun l=>turns H (2*l)
def start (H : Harvest F P) (u : Input F P) := beginWith (trades H u)
def bits (H : Harvest F P) (u : Input F P) (k : Nat) :=
  (List.range (grand u)).filter fun l=>decide (2*l∈H.cutReal (old H k))
def due (H : Harvest F P) (l : Nat) := H.ledger.p (2*l)+H.ledger.p (2*l+1)
def accounts (H : Harvest F P) (u : Input F P) :=
  Compact.accounts (span u) (reserve H.board)

theorem projectionActual (a : H.Restart sc u routes) (k : Nat) :
    card (accounts H u).sets k (start H u)=bits H u k := by
  rw [start,projection,trades,List.filter_filter]
  apply List.filter_congr
  intro l ml
  have lt : 2*l<span u := by
    rw [←PortController.totalColumns u a.present.even]
    have := List.mem_range.mp ml;omega
  have live : 2*l∈ends (graph u) := by
    rw [graph,PortController.fullLabels _ a.present.even];exact List.mem_range.mpr lt
  unfold accounts
  rw [maskBack a (by omega),onReal a lt,Harvest.cutReal]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.mem_filter,a.contact.realZone live,turns]
  exact and_comm

theorem exact (a : H.Restart sc u routes) (mk : k<(reserve H.board).cs.length) :
    price (due H) (bits H u k)=Reopen.Gauge.Word.delta H (old H k) := by
  have nd : (H.board.R++H.board.Z).Nodup :=
    ((List.sublist_append_left _ _).append (List.sublist_append_left _ _)).nodup a.contact.exact.2.2.2.1
  have eq := PortChartClosedPrice.pairMask a.present.even
    (L:=H.cutReal (old H k)) (List.filter_sublist.nodup nd)
    (fun _ mi=>(a.contact.selectedReal.mp (List.mem_filter.mp mi).1).1)
    (fun _ me=>a.contact.closedPairs (back a mk) me)
  rw [Reopen.Gauge.Word.delta,price_perm _ eq,PortChartClosedPrice.singles]
  rfl

def schedule (c : Cursor sc u) :=
  let z := after c
  roll z.book.sets (Reopen.tip z.book) (start (contactAt c).x.harvest u) z.book.cs

theorem total (reach : Reach T sc u (after c)) :
    let p:=schedule c
    let H:=(contactAt c).x.harvest
    let n:=(after c).book.cs.length
    (p.rows.map Prod.fst)=(List.range n).reverse ∧
    joins p.rows≤4*grand u ∧ p.checks≤12*(grand u*grand u) ∧
    ∀e∈p.rows,e.1<n ∧ (tags e.2).Perm (bits H u e.1) ∧
      price (due H) (tags e.2)=Reopen.Gauge.Word.delta H (old H e.1) := by
  let H:=(contactAt c).x.harvest
  let z:=after c
  let p:=schedule c
  let n:=z.book.cs.length
  have a := (cycle c).1.restart
  obtain ⟨ready,_,_,_,_,act⟩:=reach.authorized
  have doc : Docket z.book := Slice.docket ready.state.mounted.st ready.state.mounted.stock.cab
  have size := (ready.state.bounded act)
  have nle : n≤3*grand u := by
    have len := (Compact.Indexed.station ready.state.mounted.st ready.state.even).all.length_eq
    rw [Compact.count,Compact.capacity] at len
    have h : (axes z).length≤6*grand u:=size.2
    unfold n;unfold axes at h;unfold z at *;omega
  have init : (start H u).length≤grand u := by
    unfold start beginWith trades;rw [List.length_map]
    exact Nat.le_trans (List.filter_sublist.length_le) (Nat.le_of_eq List.length_range)
  have bill0 := bill z.book.sets (Reopen.tip z.book) (start H u) z.book.cs
  have len : p.rows.map Prod.fst=(List.range n).reverse := bill0.2.2.trans
    (congrArg List.reverse (renew c).1)
  have work : p.checks≤12*(grand u*grand u) :=
    Nat.le_trans bill0.2.1 (Nat.le_trans (Nat.mul_le_mul nle
      (show (start H u).length+n≤4*grand u by omega)) (by rw [Nat.mul_mul_mul_comm];exact Nat.le_refl _))
  refine ⟨len,?_,work,?_⟩
  · have bound : joins p.rows+p.left.length=(start H u).length+n := bill0.1
    change joins p.rows≤_;omega
  intro e me
  have mk : e.1<n := by
    have q : e.1∈p.rows.map Prod.fst := List.mem_map_of_mem me
    rw [len,List.mem_reverse,List.mem_range] at q;exact q
  have ke : n=(reserve H.board).cs.length := List.length_map _
  have sound := (correct (WordTree.ordered doc.shape)
    (tip:=Reopen.tip z.book) (fun _ m=>(doc.both m).1) (start H u)).1
  have perm : (tags e.2).Perm (bits H u e.1) := by
    rw [←projectionActual a];exact sound _ me
  exact ⟨mk,perm,(price_perm _ perm).trans (exact a (show e.1<(reserve H.board).cs.length by omega))⟩

#print axioms total
end WordRoll
