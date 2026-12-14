import PortSeatOrders
/-! Decode every selector from the actual replay log. The old prefix needs only immutable pre-swap route masks. -/
namespace PortSeat
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open ForestLine.Executable (Book Frontline Shelf Desk)
open PortChart.Replay (Untouched hop hopRun jumped)
open PortGauge.Form (Raw Patch fixed)
open PortGauge.Trim (rawMove Region)
open PortArm.Stack (Keep)
open PortRoster (Roster Layout Slot Encoded Shows)
set_option maxHeartbeats 1400000
set_option maxRecDepth 4800
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E H J K L M N R S T U V W X Y Z : Nat}
  {xs ys rs cs : List Nat} {f : Frontline F P} {a : Desk F P} {g : Shelf F}
  {p₀ : Region}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P}

open PortController (grand)
open PortChart.Exit (Books graph Vault)
open PortChart.Exit.Reopen (headKey bud tip cabin role marker desk stage)
open PortRecordStart (classAt xorWord)
open PortRole (Words bank)
open PortClockShift (code)
open PortScanArena (Arena mark)
open PortFreshBank (Space)
open PortArm (Directory slot owner)
open PortArm.Donor (Tagged)
open PortRoster.Stem (encode)
open ParityPrice (Lex)
variable {w : Books P} {routes : Nat→List Nat} {origin : Lex P}
open PortGauge.Reroll (takeWord takeWordRun)
open PortArm.Donor renaming bank → tagBank
open PortChart.Exit (Harvest)
open PortChart.Exit.Reopen
open PortChart.Exit.Reopen.Gauge (Pick Tray traverse visit)
open PortChart.Exit.Reopen.Gauge.Heritage (Log initialLog record listAt port write)
open PortChart.Exit.Compact (Alias paths ledger)
variable {a₀ b₀ : Alias} {f₀ : Pick F} {log₀ : Log F} {vis : Nat→Bool}
  {js : List (Nat × Option Nat)} {h : Harvest F P}
variable {pick : Option Nat} {O I : Nat}
variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
open PortChart.Exit (reserve rack roster)
open PortChart.Exit.Reopen.Gauge.Heritage (nextRoutes selector)
open PortChart.Exit.Compact (address)
open PortGauge.Trim (Logged)
open PortGauge.Trim.Pack (Mappings Stamped forward)
open PortGauge.Reroll (control controlFloor)

def itinerary (h : Harvest F P) :=
  births (reserve h.board) (selector h) (rack h.board) (reserve h.board).cs.reverse

theorem itineraryKeys (h : Harvest F P) : (itinerary h).map Prod.fst=(reserve h.board).cs.reverse :=
  keys _ _ _ _

theorem planned (a b : Alias) (routes : Nat→List Nat) (h₁ : Vault sc u (rack h.board) (reserve h.board)) :
    Script (ledger a b (reserve h.board)) (paths a b (nextRoutes h routes))
      (fun _=>true) ((itinerary h).map (alias a b)) := by
  have sub : (reserve h.board).cs.reverse ⊆ (reserve h.board).cs:=fun _ m=>List.mem_reverse.mp m
  have p₁:=freshScript h₁ (initialLog (rack h.board) routes) (selector h) rfl ((List.reverse_perm _).nodup_iff.mpr h₁.unique) sub
  exact aliased a b p₁ (by rw [keys];exact sub)

theorem picked (log : Logged h A x) (a b : Alias)
    (direct : Mappings x N T a (rack h.board).axes)
    (fit : ∀i∈(rack h.board).axes,i<N)
    (cover : h.board.new=xs++ys) (bnd : J≤B) :
    Order x N O I U T J (ledger a b (reserve h.board)) routes B (A+xs.length)
      ((births (reserve h.board) (selector h)
        (traverse (reserve h.board) (selector h) (rack h.board) (h.board.old++xs)) ys).map (alias a b)) := by
  induction ys generalizing B xs with
  | nil => trivial
  | cons k ks ih =>
    obtain ⟨r,atA,choice,m⟩:=log.new xs k ks cover
    have small:=fit _ m
    rw [births,choice,List.map_cons]
    refine ⟨?_,?_⟩
    · refine ⟨bnd,r,small,atA,?_⟩
      rw [direct.direct _ small,forward,ite_eq_left m]
    have c : h.board.new=(xs++[k])++ks:=by rw [cover,List.append_assoc,List.singleton_append]
    have d:=ih c (B:=B+7) (by omega)
    rw [List.length_append,List.length_singleton,←Nat.add_assoc A,←List.append_assoc,
      traverse,List.foldl_append,List.foldl_cons,List.foldl_nil] at d
    rw [advanceLog,ite_eq_left bnd]
    exact d

theorem collected (log : Logged h A x) (a b : Alias)
    (direct : Mappings x N T a (rack h.board).axes)
    (fit : ∀i∈(rack h.board).axes,i<N)
    (read : ∀i<N,x.index (I+i)=U+address N a (rack h.board).axes i)
    (vault : Vault sc u (rack h.board) (reserve h.board))
    (prior : History x N O (reserve h.board) routes B ys)
    (cover : h.board.old=xs++ys) (split : J=B+7*ys.length) :
    Order x N O I U T J (ledger a b (reserve h.board)) (paths a b (nextRoutes h routes)) B A
      ((births (reserve h.board) (selector h)
        (traverse (reserve h.board) (selector h) (rack h.board) xs) (ys++h.board.new)).map (alias a b)) := by
  induction ys generalizing B xs with
  | nil =>
    rw [List.append_nil] at cover
    rw [List.length_nil] at split
    have d:=picked (J:=J) (B:=B) (O:=O) (I:=I) (U:=U) (routes:=paths a b (nextRoutes h routes))
      log a b direct fit (xs:=[]) (ys:=h.board.new) rfl (by omega)
    rw [List.length_nil,Nat.add_zero,List.append_nil,cover] at d
    exact d
  | cons k ks ih =>
    have old : k∈h.board.old:=by rw [cover];exact List.mem_append_right _ List.mem_cons_self
    have mk : k∈(reserve h.board).cs:=List.mem_reverse.mpr (List.mem_append_left _ old)
    rw [List.length_cons] at split
    have lt : B<J :=by omega
    rw [List.cons_append,births,log.old _ old,List.map_cons]
    refine ⟨aliasHistory prior lt a b (vault.scope k mk) fit read (oldData log routes old),?_⟩
    have c : h.board.old=(xs++[k])++ks:=by rw [cover,List.append_assoc,List.singleton_append]
    have d:=ih prior.2.2.2 c (by omega)
    rw [traverse,List.foldl_append,List.foldl_cons,List.foldl_nil] at d
    rw [advanceLog,ite_eq_right (by omega)]
    exact d

theorem bundled (log : Logged h A x) (a b : Alias)
    (direct : Mappings x N T a (rack h.board).axes)
    (fit : ∀i∈(rack h.board).axes,i<N)
    (read : ∀i<N,x.index (I+i)=U+address N a (rack h.board).axes i)
    (vault : Vault sc u (rack h.board) (reserve h.board))
    (prior : History x N O (reserve h.board) routes B h.board.old)
    (split : J=B+7*h.board.old.length)
    (cards : Stamped x N (reserve h.board) a b B D R (reserve h.board).cs.reverse)
    (high : E≤R) :
    Bundle x N O I U T J E (ledger a b (reserve h.board)) (paths a b (nextRoutes h routes))
      B A ((itinerary h).map (alias a b)) := by
  have d:=collected log a b direct fit read vault prior (xs:=[]) rfl split
  have ans : Order x N O I U T J (ledger a b (reserve h.board)) (paths a b (nextRoutes h routes))
      B A ((itinerary h).map (alias a b)) := by
    unfold itinerary
    rw [show (reserve h.board).cs.reverse=h.board.old++h.board.new by
      change (h.board.old++h.board.new).reverse.reverse=_
      exact List.reverse_reverse _]
    exact d
  exact ans.weave (by rw [itineraryKeys];exact cards) high
#print axioms itineraryKeys
#print axioms planned
#print axioms picked
#print axioms collected
#print axioms bundled

end PortSeat
