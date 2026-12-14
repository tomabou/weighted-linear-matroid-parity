import PortChartBoundaryRay
/-! Contraction identities for the full old row and the signed old
column.  They hold on every post coordinate, including retired ones. -/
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

def leftAway (b : Proposal F (Lex P)) (j x i : Nat) : F :=
  if b.zones j i then 0 else leftCoeff b x i

def rightAway (b : Proposal F (Lex P)) (l y i : Nat) : F :=
  if b.zones l i then 0 else rightCoeff b y i

theorem divide (ann : Annotated b G) : (surround b).Perm (contraZone b ++ b.target) := by
  apply ParityInvariantTriangle.pieces ann.grid ann.sized.2.1
  intro i mi
  by_cases e:i∈b.src
  · exact List.mem_append_left _ e
  exact List.mem_append_right _ (active ann mi e)

theorem fullRow (w₀ : Packet b M v) (mx : x∈b.src) (mi : i∈contraZone b) :
    lin b.target (fun j=>leftCoeff b x j * reflected b M j i)=leftCoeff b x i := by
  have out : i∉b.target:=fun q=>oppositeBanks q mi
  refine Eq.trans ?_ (colProd w₀.prod w₀.basis.2.1 mx i).symm
  apply congr_lin
  intro j mj
  rw [mirrorAt mj mi]
  simp only [leftCoeff,column,ite_eq_right out]

theorem fullColumn (ann : Annotated b G) (w₀ : Packet b M v)
    (my : y∈b.beforeCols++b.T) (mi : i∈b.target) :
    lin (contraZone b) (fun j=>rightCoeff b y j * reflected b M i j)= -rightCoeff b y i := by
  let f := fun j=>rightCoeff b y j * column b.target M i j
  have eq:=reverseProd w₀.basis ann.sized.1 w₀.prod mi y
  have dis:= (List.nodup_append.mp ann.grid).2.2
  have ny:y∉b.src:=fun q=>dis _ q _ my rfl
  have first:lin b.src f= -column b.target M i y := by
    rw [eq]
    change lin b.src f = -(lin b.src _)
    have aux : lin b.src f + mv (column b.target M) b.src
        (fun a=>column b.src (b.installed b.matching) a y) i=0 := by
      unfold mv
      rw [←lin_add]
      apply zero_lin
      intro j mj
      have ne : j≠y:=fun e=>ny (e ▸ mj)
      dsimp only [f,rightCoeff]
      rw [ite_eq_right ne,ite_eq_left mj,show column b.src (b.installed b.matching) j y=
        b.installed b.matching j y from ite_eq_right ny]
      grind only
    grind only [mv]
  have last:lin (b.beforeCols++b.T) f=column b.target M i y := by
    refine Eq.trans ?_ (ParityCheck.pick _ (column b.target M i) _ my
      (List.nodup_append.mp ann.grid).2.1)
    apply congr_lin
    intro j mj
    have nj:j∉b.src:=fun q=>dis _ q _ mj rfl
    simp only [f,rightCoeff,ite_eq_right nj,eq_comm]
  have hit : lin b.target f = rightCoeff b y i := by
    refine Eq.trans ?_ (ParityCheck.pick _ (rightCoeff b y) _ mi w₀.basis.2.1)
    apply congr_lin
    intro j mj
    simp only [f,column,ite_eq_left mj,eq_comm]
    grind only
  have n : lin (surround b) f=0 := by
    rw [surround,lin_append,first,last];grind only
  rw [lin_perm f (divide ann),lin_append,hit] at n
  have e : lin (contraZone b) (fun j=>rightCoeff b y j * reflected b M i j)=
      lin (contraZone b) f := by
    apply congr_lin
    intro j mj
    rw [mirrorAt mi mj]
    have out:j∉b.target:=fun q=>oppositeBanks q mj
    simp only [f,column,ite_eq_right out]
  rw [e]
  grind only

#print axioms divide
#print axioms fullRow
#print axioms fullColumn
end PortChart.Exit.Boundary
