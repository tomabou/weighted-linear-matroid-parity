import PortChartBoundaryGoal
/-! Finite nested elimination of all encountered deleted tip coordinates.
Every smaller problem has a fresh exposed old donor; old silent slots may
themselves carry arbitrarily many stricter descendants. -/
namespace PortChart.Exit.Boundary
open Lean.Grind ParityCode ParityPrice ParityBud ParityConnectGate ParityPeelPass
  ParityShieldRound ParityShieldCarry ForestLine.Executable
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

open ParityBridge ParityInsertAug ParityNonzero ParityConnectPivot
  PortChart.Boundary ParityBud
open ParityPivotDual (col)
variable {b : Proposal F (Lex P)} {G : ParityBR.Graph Nat}
  {v n : Nat→Lex P} {A M : Nat→Nat→F} {e r t : Nat}

variable {side : Bool} {o d : Option Nat} {z g : Nat}


open ParityShieldPort (depth)
open PortPivot
variable (a : h.Contact sc u) (pkt : Packet h.board M v)
  (zero : Zero h.board v)
local notation "B" => h.board
local notation "W" => h.ledger
local notation "D₀" => bud h.ledger k
local notation "T₀" => tip h.ledger k
local notation "dep" => depth h.board.zones h.board.p h.board.cs

variable {m : Nat→Nat} {N : Nat→Nat→F}
  (busy : h.Busy u) (p : Folios sc u h.front h.ledger routes)
  (both : Double h.front.desk.shelf h.ledger)
  (prior : Archive u h.front h.ledger routes storage)
  (guarded : Guarded h u routes M N v)
  (mk : k∈h.board.new) (c : Child (reserve h.board) j k)
  (one : Only (h.board.installed h.board.matching) (h.board.X++h.board.C)
    (h.board.Y++h.board.T) m)
local notation "R₀" => reserve h.board
local notation "A₀" => h.restarted u routes

open Flow
variable {xs ys : List Nat} {α β γ : Nat→F}


include a
theorem underneath (mj : j∈(W).cs) (ml : l∈(B).new)
    (inside : (B).zones j (tip (W) l)=true) :
    Below (W).sets l j := by
  have on:= ((W).oldZone (a:=h.front.desk) (a.onShelf (a.newTip ml)) j).symm.trans inside
  exact (Docket.originalContact a).below (a.visitedFee ml).1 mj on

theorem safeOutside (mj : j∈(W).cs) (ml : l∈(B).new) (sub : Below (W).sets l j)
    (off : (B).zones j y=false) (safe : y≠bud (R₀) j) :
    (B).zones l y=false ∧ y≠bud (R₀) l := by
  refine ⟨Bool.eq_false_iff.mpr (fun q=>Bool.false_ne_true (off.symm.trans (sub _ q))),?_⟩
  intro hit
  have ne:l≠j:=by rintro rfl;exact safe hit
  have yes : (B).zones j (bud (R₀) l)=true :=
    (launchShare a mj ml ne).symm.trans (sub _ ((grove a).tip _ ml))
  exact Bool.false_ne_true (off.symm.trans (hit.symm ▸ yes))

theorem shines (mj : j∈(W).cs) (ml : l∈(B).new) (sub : Below (W).sets l j)
    (off : (W).sets j z=false) (safe : z≠bud (W) j)
    (hit : Touch h.front.desk.shelf.M x z) : exposed h.front.desk.shelf (W) l x := by
  have lo : (W).sets l z=false:=Bool.eq_false_iff.mpr (fun q=>
    Bool.false_ne_true (off.symm.trans (sub _ q)))
  have no : z≠bud (W) l := by
    intro same
    have ne:l≠j:=by rintro rfl;exact safe same
    have lc:=(a.visitedFee ml).1
    have d:=Docket.originalContact a
    have ev : (W).sets j (bud (W) l)=(W).sets j (tip (W) l) :=
      Classical.byContradiction (fun e=>ne (((d.door lc mj).mp e).symm))
    rw [same,ev,sub _ (d.both lc).1] at off
    contradiction
  exact ⟨z,by simp [cabin,lo,no],hit⟩

theorem exposedStep (mk₀ : k∈(W).cs) (ml : l∈(B).new) (ne : l≠k)
    (sub : Below (W).sets l k)
    (rx : Pivot h.front.desk.shelf (W) k r) :
    exposed h.front.desk.shelf (W) l r := by
  have lc:=(a.visitedFee ml).1
  have d:=Docket.originalContact a
  have out : (W).sets l (T₀)=false := by
    have same : (W).sets l (D₀)=(W).sets l (T₀) :=
      Classical.byContradiction (fun e=>ne ((d.door mk₀ lc).mp e))
    exact Bool.eq_false_iff.mpr (fun e=>Bool.false_ne_true
      ((d.both mk₀).2.1.symm.trans (sub _ (same.trans e))))
  have no : (T₀)≠bud (W) l := by
    intro eq
    have old : Slice.Mark (W) l (T₀) := by rw [eq];exact Slice.outer
    exact ne (Slice.oneMark a.phase.base lc mk₀ old Slice.innerTip)
  exact ⟨T₀,by simp [cabin,out,no],rx.hit.symm⟩

include pkt p prior both
theorem tipUnwind (quiet : Hushed h N v) (fees : Tight (B).amount (amt (B) v) N)
    (mj : j∈(W).cs) (off : (B).zones j y=false) (safe : y≠bud (R₀) j)
    (mx : x∈originalList (B) side) (gate : i∈gates (B) side)
    (weight : wing (B) side j x i≠0) (hit : Raw (B) N i y)
    (pay : (B).amount x y=v x+amt (B) v y)
    (light : ∀n∈(B).new,Below (W).sets n j→exposed h.front.desk.shelf (W) n x) :
    ∃z,(B).zones j z=true ∧ Untipped h z ∧ Raw (B) N z y := by
  have yes:=(wingRhs (k:=j) a pkt (Origin.first mx).banked _ gate weight).1
  by_cases done : Untipped h i
  · exact ⟨_,yes,done,hit⟩
  let bad:=fun n=> n∈(B).new ∧ Below (W).sets n j ∧ Raw (B) N (tip (W) n) y ∧
      ∃r,Pivot h.front.desk.shelf (W) n r ∧ exposed h.front.desk.shelf (W) n r
  have some : ∃n∈(W).cs.reverse,bad n := by
    apply Classical.byContradiction
    intro none
    apply done
    intro n mn eq
    subst i
    have sub:=underneath a mj mn yes
    have out:=(safeOutside a mj mn sub off safe).1
    have donor:=aim a pkt mn mx gate weight out pay (tagged fees hit)
    exact none ⟨_,List.mem_reverse.mpr donor.key,mn,sub,hit,_,donor,light _ mn sub⟩
  obtain ⟨k,_,⟨m,sub,target,r,donor,lit⟩,best⟩:=firstBad a.cards.shape.order some
  obtain ⟨out,spare⟩:=safeOutside a mj m sub off safe
  obtain ⟨z,rx,price,s₀,rz,i,ib,ibond,ne,xhit⟩:=
    stepTip a pkt p both prior m quiet fees donor lit out spare target
  have on:=(wingRhs a pkt (Origin.first rz).banked _ ib ibond).1
  refine ⟨i,sub _ on,?_,xhit⟩
  intro l ml eq
  subst i
  have low:=underneath a donor.key ml on
  have low':Below (W).sets l j:=fun z m=>sub _ (low z m)
  have ext:=(safeOutside a mj ml low' off safe).1
  have dl:=aim a pkt ml rz ib ibond ext price (tagged fees xhit)
  have diff:l≠k:=by rintro rfl;exact ne rfl
  have second : bad l:=⟨ml,low',xhit,z,dl,exposedStep a donor.key ml diff low rx⟩
  exact diff (best _ (List.mem_reverse.mpr dl.key) second low)

#print axioms underneath
#print axioms safeOutside
#print axioms shines
#print axioms exposedStep
#print axioms tipUnwind
end PortChart.Exit.Boundary
