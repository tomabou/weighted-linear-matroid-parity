import PortChartBoundaryRayProduct
/-! Signed contractions. The omitted rectangle is the *only* possible
correction to an old tight interchild cell. No path uniqueness is assumed. -/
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


theorem mixPlusR (xs ys : List Nat) (α β γ : Nat→F) (N : Nat→Nat→F) :
    mix xs ys α (fun i=>β i + γ i) N =
      mix xs ys α β N + mix xs ys α γ N := by
  unfold mix
  rw [←lin_add]
  apply congr_lin
  intro i _
  have e : lin ys (fun j=>(β j + γ j)*N i j) =
      lin ys (fun j=>β j*N i j) + lin ys (fun j=>γ j*N i j) := by
    rw [←lin_add]
    exact congr_lin _ (fun _ _=>by grind only)
  rw [e];grind only

theorem mixPlusL (xs ys : List Nat) (α β γ : Nat→F) (N : Nat→Nat→F) :
    mix xs ys (fun i=>α i + β i) γ N =
      mix xs ys α γ N + mix xs ys β γ N := by
  unfold mix
  rw [←lin_add]
  exact congr_lin _ (fun _ _=>by grind only)

theorem billSaved (ann : Annotated b G) (mx : x∈b.src) (my : y∈b.beforeCols++b.T)
    (on : b.zones j x=true) (off : b.zones j y=false) :
    lin (surround b) (fun i=>leftRay b j x i * rightCoeff b y i)=
      -(b.installed b.matching x y) := by
  have ds:=(List.nodup_append.mp ann.grid).2.2
  rw [surround,lin_append,zero_lin (b.beforeCols++b.T) _ (by
    intro i mi
    have ni : i∉b.src:=fun h=>ds _ h _ mi rfl
    unfold leftRay rightCoeff
    by_cases h:i=y
    · rw [h,ite_eq_right (by rw [off];decide)];grind only
    rw [ite_eq_right h,ite_eq_right ni];grind only)]
  have e : lin b.src (fun i=>leftRay b j x i * rightCoeff b y i)=
      rightCoeff b y x := by
    refine Eq.trans ?_ (ParityCheck.pick _ _ _ mx ann.sized.1)
    apply congr_lin
    intro i mi
    unfold leftRay leftCoeff column
    by_cases hi:i=x
    · rw [hi,ite_eq_left on,ite_eq_left mx]
    simp only [ite_eq_left mi,ite_eq_right hi,ite_eq_right (Ne.symm hi),ite_self]
  have ne:=ds _ mx _ my
  rw [e,rightCoeff,ite_eq_right ne,ite_eq_left mx]
  grind only

theorem billHidden (mx : x∈b.src) (xx : b.zones j x=true) (xo : b.zones l x=false)
    (yy : b.zones j y=false) (yo : b.zones l y=true) (i : Nat) :
    leftRay b j x i * rightCoeff b y i = rightAway b l y i * leftCoeff b x i := by
  unfold leftRay rightAway rightCoeff leftCoeff column
  by_cases hx:i=x
  · rw [hx,ite_eq_left xx,ite_eq_left mx,ite_eq_right (show b.zones l x≠true by rw [xo];decide)];grind only
  by_cases hy:i=y
  · rw [hy,ite_eq_right (show b.zones j y≠true by rw [yy];decide),ite_eq_left yo];grind only
  rw [ite_eq_right hy]
  by_cases mem:i∈b.src
  · rw [ite_eq_left mem,ite_eq_left mem,ite_eq_right hx];grind only
  rw [ite_eq_right mem,ite_eq_right mem];grind only

theorem rectangle (ann : Annotated b G) (w₀ : Packet b M v)
    (mx : x∈b.src) (my : y∈b.beforeCols++b.T)
    (xx : b.zones j x=true) (xo : b.zones l x=false)
    (yy : b.zones j y=false) (yo : b.zones l y=true) :
    mix b.target (contraZone b) (leftRay b j x) (rightRay b l y) (reflected b M)=
      b.installed b.matching x y +
      mix b.target (contraZone b) (leftAway b j x) (rightAway b l y) (reflected b M) := by
  let f:=fun i=>leftRay b j x i * rightCoeff b y i
  have e:=billSaved ann mx my xx yy
  rw [lin_perm _ (divide ann),lin_append] at e
  have p : mix b.target (contraZone b) (leftRay b j x) (rightCoeff b y) (reflected b M) +
      lin b.target f = 0 := by
    unfold mix
    rw [←lin_add]
    apply zero_lin
    intro i mi
    rw [fullColumn ann w₀ my mi]
    dsimp only [f]
    grind only
  have q : mix b.target (contraZone b) (leftCoeff b x) (rightAway b l y)
      (reflected b M) = lin (contraZone b) f := by
    rw [mixSwap]
    apply congr_lin
    intro i mi
    rw [fullRow w₀ mx mi]
    exact (billHidden mx xx xo yy yo i).symm
  have er : rightCoeff b y=fun i=>rightRay b l y i + rightAway b l y i := by
    funext i
    unfold rightRay rightAway
    split <;> grind only
  have el : leftCoeff b x=fun i=>leftRay b j x i + leftAway b j x i := by
    funext i
    unfold leftRay leftAway
    split <;> grind only
  rw [er,mixPlusR] at p
  rw [el,mixPlusL] at q
  change lin (contraZone b) f + lin b.target f = _ at e
  grind only

#print axioms mixPlusR
#print axioms mixPlusL
#print axioms billSaved
#print axioms billHidden
#print axioms rectangle
end PortChart.Exit.Boundary
