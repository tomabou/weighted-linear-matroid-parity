import BoardFluxCenterWing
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


open Slice Slice.Zone
theorem distinctSupport (R:Nat→Nat→Prop)
    (apart : ∀u v w,R u w→R v w→u=v) (xs ys:List Nat)
    (nd : xs.Nodup) (total : ∀u∈xs,∃v∈ys,R u v) : xs.length≤ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨y,my,xy⟩:=total _ List.mem_cons_self
    obtain ⟨abs,tail⟩:=List.nodup_cons.mp nd
    have q:xs.length≤(ys.erase y).length := by
      apply ih _ tail
      intro i mi
      obtain ⟨j,mj,hit⟩:=total i (List.mem_cons_of_mem _ mi)
      have ne:j≠y:=by
        rintro rfl
        exact abs ((apart _ _ _ hit xy) ▸ mi)
      exact ⟨j,(List.mem_erase_of_ne ne).mpr mj,hit⟩
    rw [List.length_erase_of_mem my] at q
    have positive:0<ys.length:=List.length_pos_of_mem my
    rw [List.length_cons];omega

def HH (w:Books P) (s:Frontline F P) (k:Nat) :=
  (∃l n x y,Child w l k ∧ Child w n k ∧ l≠n ∧ w.sets l x=true ∧ w.sets n y=true ∧
    (w.wires s.desk).edge x y) ∨
    ∃l x,Child w l k ∧ w.sets l x=true ∧ (w.wires s.desk).edge x (tip w k)

/-- A page missing a direct bud has more odd occupied children
    than it has remaining direct buds. Thus it must supply an HH contact. -/
theorem deficitSource {disc : Disc} (Z:Zone sc u s w k disc)
    (d:Child w j k) (cover:AllUnder u w k)
    (old:Witness u s w k (w.stalk j)) : HH w s k := by
  classical
  apply Classical.byContradiction
  intro no
  obtain ⟨L,mi,q,m,mat⟩:=old
  let seen := fun l=>Child w l k ∧ (w.link l).1∈w.stalk k::L
  let ls:=w.cs.filter (fun l=>decide (seen l))
  have iff₀ {l}: l∈ls↔seen l:=by
    rw [show ls=w.cs.filter (fun l=>decide (seen l)) from rfl,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun t=>⟨t.1.key,t⟩⟩
  have mj : j∈ls := iff₀.mpr ⟨d,(q.selected d.key outer).mp (List.mem_cons_of_mem _ mi)⟩
  let R := fun l n=>Child w l k ∧ w.sets l (m (w.stalk n))=true
  have apart : ∀l n r,R l r→R n r→l=n :=
    fun _ _ _ e f=>e.1.unique Z.vault.top.lam f.1 e.2 f.2
  suffices ls.length≤(ls.erase j).length by
    rw [List.length_erase_of_mem mj] at this
    have positive : 0<ls.length:=List.length_pos_of_mem mj
    omega
  apply distinctSupport R apart _ _ (Z.docket.nd.filter _)
  intro l ml
  obtain ⟨e,present⟩:=iff₀.mp ml
  have off : w.sets l (w.stalk j)=false:=childFree Z.vault d _ e
  obtain ⟨x,hit,inside,leave⟩:=q.awayExists Z.base Z.slot Z.cab e.key present mat off
  have edge:=mat.edge _ hit
  have y:=(mat.maps _ hit)
  rcases Z.bifurcate (q.inner _ y.1) cover with tipEnd|⟨n,f,on⟩|⟨n,f,eq⟩
  · rw [tipEnd] at edge
    exact False.elim (no (.inr ⟨l,x,e,inside,edge⟩))
  · have ne:l≠n:=by rintro rfl;exact Bool.false_ne_true (leave.symm.trans on)
    exact False.elim (no (.inl ⟨l,n,x,m x,e,f,ne,inside,on,edge⟩))
  have ne:n≠j:=by rintro rfl;exact y.2 eq
  have mem:w.stalk n∈L := eq ▸ y.1
  have listed:n∈ls:=iff₀.mpr ⟨f,(q.selected f.key outer).mp (List.mem_cons_of_mem _ mem)⟩
  refine ⟨n,(List.mem_erase_of_ne ne).mpr listed,e,?_⟩
  rw [←eq,mat.inv _ hit]
  exact inside

end Boundary


#print axioms Boundary.deficitSource
end PortChart.Exit
