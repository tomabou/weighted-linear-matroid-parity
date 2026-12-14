import PortChartBoundaryEcho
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
  (zero : Zero h.board v) (mk : k∈h.board.new)
local notation "B" => h.board
local notation "W" => h.ledger
local notation "D₀" => bud h.ledger k
local notation "T₀" => tip h.ledger k
local notation "dep" => depth h.board.zones h.board.p h.board.cs

theorem firstBad {S : Nat→Nat→Bool} {L : List Nat} {bad : Nat→Prop}
    (ordered : L.Pairwise (fun i j=>¬Below S j i)) (some : ∃i∈L,bad i) :
    ∃i∈L,bad i ∧ ∀j∈L,bad j → Below S j i → j=i := by
  induction L with
  | nil => obtain ⟨j,no,_⟩:=some; contradiction
  | cons i L ih =>
    obtain ⟨first,tail⟩:=List.pairwise_cons.mp ordered
    by_cases b:bad i
    · refine ⟨i,List.mem_cons_self,b,?_⟩
      intro j mj _ sub
      exact (List.mem_cons.mp mj).resolve_right (fun m=>first _ m sub)
    obtain ⟨j,mj,hj⟩:=some
    have q: j∈L := (List.mem_cons.mp mj).resolve_left (fun e=>b (e ▸ hj))
    obtain ⟨z,mz,hz,yes⟩:=ih tail ⟨_,q,hj⟩
    refine ⟨z,List.mem_cons_of_mem _ mz,hz,?_⟩
    intro x mx hx
    exact yes x ((List.mem_cons.mp mx).resolve_left (fun e=>b (e ▸ hx))) hx

theorem fixedOriginal (ann : Annotated b G) (mi : i∈b.X++b.Y) (mj : j∈b.X++b.Y) :
    b.installed b.matching i j=b.M i j := by
  have nd : ((b.X++b.C)++(b.Y++b.T)).Nodup:=ParityAugment.disjoint ann.plan.labels
  obtain ⟨r,cross,c⟩:=List.nodup_append.mp nd
  apply ParityInstall.keep
  · intro p mp eq
    have m : p.col∈b.C:=List.mem_map.mpr ⟨_,mp,rfl⟩
    rcases List.mem_append.mp mi with xi|yi
    · exact (List.nodup_append.mp r).2.2 _ xi _ m eq
    exact c _ (List.mem_append_right _ m) _ (List.mem_append_left _ yi) eq.symm
  intro p mp eq
  have m : p.row∈b.T:=List.mem_map.mpr ⟨_,mp,rfl⟩
  rcases List.mem_append.mp mj with xj|yj
  · exact c _ (List.mem_append_left _ xj) _ (List.mem_append_right _ m) eq
  exact (List.nodup_append.mp cross).2.2 _ yj _ m eq

include a
theorem thrown (mi : i∈((B).X++(B).C)++((B).Y++(B).T))
    (out : i∉(B).rows++(B).cols) :
    ∃l∈(B).new,Slice.Mark (W) l i := by
  have no := fun (hi:i∈(B).rows) =>out (List.mem_append_left _ hi)
  have no' := fun (hi:i∈(B).cols) =>out (List.mem_append_right _ hi)
  have ids : i∈(B).U++(B).W := by
    rcases List.mem_append.mp mi with l|r
    · rcases List.mem_append.mp l with x|y
      · rcases List.mem_append.mp x with e|e
        · exact (no' (List.mem_append_left _ (List.mem_append_right _ e))).elim
        exact List.mem_append_left _ e
      exact (no' (List.mem_append_right _ (List.mem_append_right _ y))).elim
    rcases List.mem_append.mp r with x|y
    · rcases List.mem_append.mp x with e|e
      · exact (no (List.mem_append_left _ (List.mem_append_right _ e))).elim
      exact List.mem_append_right _ e
    exact (no (List.mem_append_right _ (List.mem_append_right _ y))).elim
  have lab : i∈h.front.desk.shelf.D++h.front.desk.shelf.E := by
    rcases List.mem_append.mp ids with left|right
    · exact List.mem_append_left _ (List.mem_filter.mp left).1
    exact List.mem_append_right _ (List.mem_filter.mp right).1
  have chosen : i∈h.sites := by
    rcases List.mem_append.mp ids with left|right
    · exact List.mem_append_left _ (List.mem_append_right _ left)
    exact List.mem_append_right _ (List.mem_append_right _ right)
  obtain ⟨l,m,mark⟩:=Slice.named a.phase.base lab
  exact ⟨l,(a.atDisk m mark).mp chosen,mark⟩

#print axioms firstBad
#print axioms fixedOriginal
#print axioms thrown
end PortChart.Exit.Boundary
