import BoardFluxSpikeTerm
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

variable (mx:x∈originalList h.board side) (mi:i∈gates h.board side)
    (diff:i≠tip h.ledger k) (off:h.board.zones l i=false)
    (nz:fullWing h.board side x i≠0) (raw:Raw h.board M i (bud h.ledger n))
    (cost:h.board.amount x (bud h.ledger n)=v x+amt h.board v (bud h.ledger n))

include a pkt mk e mx mi on d nz raw cost
theorem spikeFees : (B).zones k i=true ∧
    (B).amount x i=v x-amt (B) v i ∧ (B).amount i B₁=amt (B) v i+amt (B) v B₁ := by
  have l₁:=fullLow a pkt (Origin.first mx).banked mi nz
  have l₂:=rawBound pkt raw
  have q:=allTri a x i B₁
  refine ⟨?_,by grind only,by grind only⟩
  have xk := (oldMask a (Origin.first mx) k).trans (d.below _ on)
  have kc := (a.visitedFee mk).1
  have bk := (color a mk e kc).trans (oldEnds a mk).1
  cases flag:(B).zones k i
  · have nn : ∀k∈(B).cs,0≤(B).p k:=fun _ m=>(a.paid _ m).1
    have strict:=ForestLine.CutShear.strict nn kc (a.paid _ kc) (xk.trans bk.symm)
      (d:=i) (by rw [flag,bk];decide)
    unfold Proposal.amount at l₁ l₂ cost
    grind only
  rfl

omit mk e raw cost in
include off in
theorem spikeInst (fee:(B).amount x i=v x-amt (B) v i) :
    i∈bank (B) (!side) ∧ panel (B) side x i≠0 ∧ (B).amount x i=v x+v i := by
  have ne : i≠x := by
    intro q;subst i
    exact Bool.false_ne_true (off.symm.trans ((oldMask a (Origin.first mx) l).trans on))
  have ax:=(Origin.first mx).banked
  cases side
  · rcases fromRight x mi nz with q|⟨m,h₁⟩
    · contradiction
    refine ⟨m,h₁,?_⟩
    have miss : i∉(B).target := oppositeGate _ false mi
    unfold amt PortChart.Boundary.moved col at fee
    rw [ite_eq_right miss,ite_eq_left m] at fee;grind only
  rcases rowProject ax nz with q|⟨m,h₁⟩
  · contradiction
  have mt : i∈(B).target := mi
  change i∉(B).src at m
  refine ⟨active a.annotation mi m,h₁,?_⟩
  unfold amt PortChart.Boundary.moved col at fee
  rw [ite_eq_left mt,ite_eq_right m] at fee;grind only

omit pkt mx mi d on nz raw cost in
include eq diff in
theorem spikeOld (z:Origin (B) side i y o) (ty:y=T₀)
    (proj:∀f∈(B).new,o=some f→(B).zones f y=true) : False := by
  cases z with
  | first => exact diff ty
  | @copy f nf =>
    have c₁ := proj f nf rfl
    have zf : (B).zones f (copies (B) side f)=false := by
      apply Bool.eq_false_iff.mpr
      exact fun p=>splitMasks a.annotation nf side (p.trans c₁.symm)
    have cross:=shadowSite a nf zf
    rw [ty] at cross
    have old:=cross.2.2
    change h.ledger.sets f ((B).matching T₀)=false at old
    rw [eq,commonColor (Docket.originalContact a) (a.visitedFee mk).1 e
      (a.visitedFee nf).1,cross.2.1] at old
    contradiction

include p both prior hit diff off eq
theorem spikeTrace : i=T₁ ∧ (B).amount B₁ i=amt (B) v B₁+amt (B) v i := by
  obtain ⟨into,fee,z⟩:=spikeFees a pkt mk d on e mx mi nz raw cost
  refine ⟨?_,by rw [reflectSep,z,AddCommMonoid.add_comm]⟩
  apply Classical.byContradiction
  intro nt
  obtain ⟨m,f₀,h₀⟩:=spikeInst a pkt d on mx mi off nz fee
  obtain ⟨y,o,s₀⟩:=originAt m
  have r₀ : Origin (B) side x x none:=.first mx
  have X: (B).zones l x=true:=(oldMask a r₀ l).trans on
  have yK:=country a mk r₀ s₀ d on into off nt f₀
  have yOut:=(distance a.annotation d.key r₀ s₀ X off f₀).2.1
  have ty:=anchorOnly a mk p both prior d on hit yK.1 ((oldMask a s₀ l).symm.trans yOut)
    (baseWire a pkt d.key r₀ s₀ X off f₀ h₀)
  exact spikeOld a mk e eq diff s₀ ty yK.2

end Boundary


#print axioms Boundary.spikeTrace
end PortChart.Exit
