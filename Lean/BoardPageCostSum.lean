import BoardPageCostFace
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

include a
theorem census (f:Nat→Int) :
    cost (sep h.ledger.sets f h.ledger.cs) (edges h) = price f h.board.new := by
  let H := h.ledger
  let g := fun i=>if i∈h.board.new then f i else 0
  suffices ∀ bs : List Nat,bs⊆H.cs→cost (sep H.sets f bs) (edges h)=price g bs by
    rw [this _ (fun _ m=>m)]
    change price g h.board.cs=_
    rw [←price_perm g a.annotation.all,ParityOptimal.price_append]
    have nd := List.nodup_append.mp (a.annotation.all.nodup_iff.mpr a.annotation.ids)
    have left : price g h.board.old = price (fun _ => (0:Int)) h.board.old := by
      unfold price
      exact congrArg List.sum (List.map_congr_left (fun l ml=>ite_eq_right (fun z=>nd.2.2 l ml l z rfl)))
    have right : price g h.board.new=price f h.board.new := by
      unfold price
      exact congrArg List.sum (List.map_congr_left (fun _ m=>ite_eq_left m))
    rw [left,right]
    suffices ∀ xs : List Nat,price (fun _ => (0:Int)) xs=0 by
      rw [this];omega
    intro xs
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      change (0:Int)+price (fun _=>0) xs=0
      rw [ih];rfl
  intro bs
  induction bs with
  | nil => intro _;rw [cost_nil];rfl
  | cons l ls ih =>
    intro sub
    rw [cost_cons,ih (fun _ x=>sub (List.mem_cons_of_mem _ x))]
    have c₀ := sub List.mem_cons_self
    change copies (f l) (ParityBud.crosses (H.sets l) (edges h)) + price g ls=g l+price g ls
    by_cases hit : l∈h.board.new
    · rw [countNewContact a hit,copies,copies]
      have z : g l=f l := ite_eq_left hit
      rw [z];omega
    rw [notVisitedContact a c₀ hit,copies]
    have z : g l=0 := ite_eq_right hit
    rw [z]

theorem sitesToll (Z : Slice.Zone sc u h.front h.ledger k disc) :
    price (toll h.ledger k) h.sites=price (tilt h.ledger k) h.board.new := by
  let b:=h.board
  let H:=h.ledger
  let f:=toll H k
  have reorder := ParityPeel.swap b.R b.U b.Z b.W
  change price f ((b.R++b.U)++(b.Z++b.W))=_
  rw [price_perm _ reorder,ParityOptimal.price_append f (b.R++b.Z) (b.U++b.W)]
  have real : price f (b.R++b.Z)=0 := Z.totalToll (fun _ m=>(a.selectedReal.mp m).1)
  have dummy : (b.U++b.W).Perm (ends (b.new.map H.link)) := by
    apply List.Perm.trans _ (ParityLayout.split_dummy _)
    simp only [ParityLayout.dr,ParityLayout.dc,List.map_map,Function.comp_def]
    exact a.usedSlots.1.symm.append a.usedSlots.2.symm
  rw [real,price_perm _ dummy,Int.zero_add]
  exact ParityOptimal.dummy_price f (tilt H k) b.new H.link
    (fun _ mt=>Z.linkToll (a.visitedFee mt).1)
end Harvest.Contact

#print axioms Harvest.Contact.sitesToll
end PortChart.Exit
