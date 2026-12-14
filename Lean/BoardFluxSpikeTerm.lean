import BoardFluxSpikeRaw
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


variable (prior : Archive u h.front h.ledger routes storage)
  (guarded : Guarded h u routes M N v)
  (c : Child (reserve h.board) j k)
local notation "A₀" => h.restarted u routes
open Harvest.Contact
open Slice
open PortController (grand)
open ForestLine (coeff)
open ParityPriceRead (Enc)
variable (no : ¬Slice.Lead (h.restarted u routes) (reserve h.board) k j)
  (adm:(reserve h.board).stalk j∈nextRoutes h routes k)
  (d:Child h.ledger l k) (on:h.ledger.sets l x=true)
  (hit:(h.ledger.wires h.front.desk).edge x (tip h.ledger k))
local notation "T₁" => tip (reserve h.board) k
local notation "B₁" => bud h.ledger n

variable (e:Child h.ledger n k) (nn:n∈h.board.new)
  (eq:h.board.matching (tip h.ledger k)=bud h.ledger n)


include a pkt
theorem fullOrth (mx:x∈originalList (B) side) (my:y∈originalList (B) side)
    (ne:y≠x) : Orthogonal (gates (B) side) (fullWing (B) side x) (reflected (B) M) y := by
  have mx' := (Origin.first mx).banked
  have my' := (Origin.first my).banked
  by_cases other : y∈gates (B) (!side)
  · cases side
    · have off : y∉(B).src:=fun act=>(List.nodup_append.mp a.annotation.grid).2.2 _ act _ my' rfl
      refine Eq.trans (b:=lin (contraZone (B)) (fun i=>rightCoeff (B) x i*reflected (B) M y i))
        (congr_lin _ (fun _ _=>by rw [reflection];rfl)) ?_
      rw [fullColumn a.annotation pkt mx' other,rightCoeff,ite_eq_right ne,ite_eq_right off];grind only
    change y∈(B).src at my'
    unfold Orthogonal
    change lin (B).target (fun j=>leftCoeff (B) x j * reflected (B) M j y)=0
    rw [fullRow pkt mx' other,leftCoeff,column,ite_eq_left my',ite_eq_right ne]
  apply zero_lin
  intro i mi
  rw [sameShade mi other];grind only

omit a pkt in
theorem offWitness {t:Nat} (nd:xs.Nodup) (mt:t∈xs)
    (f:Nat→F) (keep:Nat→Bool) (g:Nat→F)
    (law:lin xs (fun i=>f i*g i)=0)
    (loss:lin xs (fun i=>(if keep i then f i else 0) * lin [y] (fun _=>1*g i))=0)
    (miss:keep t=false) (onL:f t≠0) (onR:g t≠0) :
    ∃i∈xs,i≠t ∧ keep i=false ∧ f i≠0 ∧ g i≠0 := by
  let away := fun i=>if keep i then 0 else f i
  have sep : lin xs (fun i=>away i*g i)=0 := by
    rw [←law]
    conv => lhs; rw [←AddCommMonoid.add_zero (lin xs _),←loss,←lin_add]
    apply congr_lin
    intro i mi
    change away i*g i+(if keep i then f i else 0)*(1*g i+0)=f i*g i
    unfold away
    split <;>grind only
  have atT : away t ≠0 := by rw [show away t=f t by simp [away,miss]];exact onL
  obtain ⟨i,mi,neq,nz,r⟩:=different nd sep mt atT onR
  cases x₁:keep i
  · exact ⟨i,mi,neq,x₁,by simpa [away,x₁] using nz,r⟩
  exact False.elim (nz (by simp [away,x₁]))

include mk p both prior d on hit e eq
theorem spikeTerm (mx:x∈originalList (B) side) (mt:T₀∈originalList (B) (!side))
    (g:T₀∈gates (B) side) (nd:(gates (B) side).Nodup) (raw:Raw (B) M T₀ B₁)
    (nil:mix (gates (B) side) [B₁] (wing (B) side l x) (fun _=>1) (reflected (B) M)=0) :
    ∃i∈gates (B) side,i≠T₀ ∧ (B).zones l i=false ∧ fullWing (B) side x i≠0 ∧ Raw (B) M i B₁ := by
  obtain ⟨_,Z⟩:=a.originalZone p both prior mk
  have toB:=a.oldMatch.edge _ (a.newTip mk)
  change (h.ledger.wires h.front.desk).edge T₀ ((B).matching T₀) at toB
  rw [eq] at toB
  have my:=oppositeOld a mt toB.1
  have miss : (B).zones l T₀=false:=(oldMask a (Origin.first mt) _).trans (Z.safe d)
  have ne:B₁≠x:=by
    intro same
    have outside := (commonColor Z.docket Z.slot e d.key).trans (Z.safe d)
    rw [same,on] at outside
    contradiction
  have law:=fullOrth a pkt mx my ne
  have nz:fullWing (B) side x T₀≠0:=by
    have w₁:=(wingTip a mx mt (oldEnds a mk).1).mpr hit.1
    rw [wingEq,ite_eq_left (oldEnds a mk).1] at w₁
    exact w₁
  have loss:=nil
  unfold mix at loss
  simp only [wingEq] at loss
  obtain ⟨i,mi,diff,off,yes,act⟩:=offWitness (y:=B₁) nd g (fullWing (B) side x)
    ((B).zones l) (fun i=>reflected (B) M i B₁) law loss miss nz (represented.mpr raw)
  exact ⟨i,mi,diff,off,yes,represented.mp act⟩

end Boundary


#print axioms Boundary.spikeTerm
end PortChart.Exit
