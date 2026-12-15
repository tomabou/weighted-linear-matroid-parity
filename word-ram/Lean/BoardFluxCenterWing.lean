import BoardFluxCenter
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

open ParityBridge ParityInsertAug ParityNonzero ParityConnectPivot
  PortChart.Boundary ParityBud
open ParityPivotDual (col)
open ParityShieldPort (depth)
namespace Boundary
variable {b : Proposal F (Lex P)} {v : Nat→Lex P} {M : Nat→Nat→F}
  {side : Bool} {o : Option Nat}
  (a : h.Contact sc u) (pkt : Packet h.board M v)
  (z : Origin h.board side i x o)

open PortPivot Flow
local notation "B" => h.board
local notation "W" => reserve h.board
local notation "T₀" => tip h.ledger k
local notation "D₀" => bud h.ledger k
variable {N : Nat→Nat→F} {g : Tray F} {r : Nat}
  (zero : Zero h.board v)
  (mk : k∈h.board.new) (busy : h.Busy u)
  (p : Folios sc u h.front h.ledger routes)
  (both : Double h.front.desk.shelf h.ledger)

variable {xs ys : List Nat} {α β : Nat→F} {ξ η : Lex P} {n f : Nat}


local notation "D₁" => bud h.ledger n
local notation "T" => tip (W) k

theorem centerWing (a : h.Contact sc u) (pkt : Packet h.board M v)
    (zero : Zero h.board v) (stable : Stable h.board M v)
    (busy : h.Busy u) (p : Folios sc u h.front h.ledger routes)
    (both : Double h.front.desk.shelf h.ledger)
    (prior : Archive u h.front h.ledger routes storage) (mk:k∈h.board.new)
    (c : Child (reserve h.board) j k)
    (no:¬Slice.Lead (h.restarted u routes) (W) k j)
    (me:n∈h.board.new) (e:Child h.ledger n k) :
    QuietSide (B) v k (D₁) (amt (B) v (D₁)) [D₁] (fun _=>1) (imageOf (B) v M) := by
  intro l ml lo fee
  apply zero_lin
  intro i mi
  obtain rfl:=List.mem_singleton.mp mi
  suffices imageOf (B) v M (D₁) (tip (W) l)=0 by rw [this];grind only
  have spare:=siteSpare a (a.newBud me)
  by_cases eq:l=k
  · subst l
    apply Classical.byContradiction
    intro nz
    obtain ⟨N,g⟩:=guarded a pkt zero stable busy p
    have freeze : Raw (B) N (D₁) (T) :=
      g.kept (imageSpec.mp nz).2 fee (fun i mi=>
        ⟨central a mk e (a.visitedFee mi).1,spare _ mi,tipSpare a busy p mk _ mi⟩)
    exact no (centerTip a pkt mk busy p both prior g c e me freeze fee)
  have lc:=(a.visitedFee ml).1
  have off : (B).zones l (T)=false := by
    exact Bool.eq_false_iff.mpr (fun m=>Bool.false_ne_true
      (((grove a).outer _ mk).symm.trans (lo _ ((launchShare a lc mk (Ne.symm eq)).symm.trans m))))
  rw [imageSym]
  exact (imageShell a pkt zero busy p stable).front l ml _
    ((central a mk e lc).trans off) (spare _ ml)

end Boundary


#print axioms Boundary.centerWing
end PortChart.Exit
