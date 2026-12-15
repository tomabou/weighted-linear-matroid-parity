import PortChartBoundaryBeam
/-! The four-distance identity across a laminar cut allows independent
choice of the two replacement endpoints. -/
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

variable (stable : Stable h.board M v)
  {n m₀ : Nat} {side₀ : Bool} {ξ η : Lex P}
  (quiet : Hushed h N v) (fees : Tight h.board.amount (amt h.board v) N)
local notation "TK" => tip (reserve h.board) k


theorem spanShift (ann : Annotated b G) (m₀ : n∈b.cs)
    (xin : b.zones n x=true) (yin : b.zones n y=true)
    (out₁ : b.zones n i=false) (out₂ : b.zones n j=false) :
    b.amount x i+b.amount y j=b.amount x j+b.amount y i := by
  suffices ∀ L,L⊆b.cs→sep b.zones b.p L x i+sep b.zones b.p L y j=
      sep b.zones b.p L x j+sep b.zones b.p L y i from this b.cs (fun _ e=>e)
  intro L
  induction L with
  | nil => intro; rfl
  | cons k L ih =>
    intro sub
    have eq := ih (fun _ h₀=>sub (List.mem_cons_of_mem _ h₀))
    have key:=sub List.mem_cons_self
    rw [sep,sep,sep,sep]
    rcases ann.scan.lam _ m₀ _ key with lower|higher|other
    · rw [lower _ xin,lower _ yin];grind only
    · have i' : b.zones k i=false:=Bool.eq_false_iff.mpr
        (fun a=>Bool.false_ne_true (out₁.symm.trans (higher _ a)))
      have j' : b.zones k j=false:=Bool.eq_false_iff.mpr
        (fun a=>Bool.false_ne_true (out₂.symm.trans (higher _ a)))
      rw [i',j'];grind only
    rw [other _ xin,other _ yin];grind only

theorem hop (bill : Chord b.amount (amt b v) x y ξ η xs ys α β)
    (mi:i∈xs) (ni:α i≠0) (mr:r∈ys) (nr:β r≠0)
    (tie:b.amount i r=amt b v i+amt b v r) :
    b.amount x r=ξ+amt b v r ∧ b.amount y i=η+amt b v i := by
  have a:=bill.beyond mr nr
  have b₀:=bill.rev.beyond mi ni
  have c₀:=bill.tri x i r
  have d₀:=bill.tri y r i
  have e:=bill.symm r i
  have f:=bill.left.pay _ mi ni
  have g:=bill.right.pay _ mr nr
  grind only

include a pkt p both prior mk quiet fees
theorem fasten (d₀ : Child (W) l k) (e₀ : Child (W) n k) (ne : l≠n)
    (left : Beam h side l x) (right : Beam h side₀ n y)
    (fee : (B).amount x y=v x+v y)
    (mi:i∈gates (B) side) (ni:wing (B) side l x i≠0)
    (mr:r∈gates (B) side₀) (nr:wing (B) side₀ n y r≠0)
    (hit : Raw (B) N i r) :
    ∃i₁ r₁,(B).zones l i₁=true ∧ (B).zones n r₁=true ∧
      Untipped h i₁ ∧ Untipped h r₁ ∧ Raw (B) N i₁ r₁ := by
  have lm:=Beam.rhs a pkt left
  have rm:=Beam.rhs a pkt right
  have xi:=(lm _ mi ni).1
  have yr:=(rm _ mr nr).1
  have pay:=tagged fees hit
  have ⟨fst,snd⟩:=hop (duet a lm rm fee) mi ni mr nr pay
  obtain ⟨i₁,ix,ut,first⟩:=Beam.relay a pkt p both prior quiet fees left
    (beside a d₀ e₀ ne yr) (leftOutside a p mk d₀ e₀ yr) mi ni hit fst
  have offset:=spanShift a.annotation e₀.key (Beam.on a right) yr
    (beside a e₀ d₀ ne.symm xi) (beside a e₀ d₀ ne.symm ix)
  have paid : (B).amount y i₁=v y+amt (B) v i₁ := by
    have px:=tagged fees first.swap
    have py:=tagged fees hit.swap
    grind only
  obtain ⟨r₁,rx,ur,last⟩:=Beam.relay a pkt p both prior quiet fees right
    (beside a e₀ d₀ ne.symm ix) (leftOutside a p mk e₀ d₀ ix) mr nr first.swap paid
  exact ⟨_,_,ix,rx,ut,ur,last.swap⟩

#print axioms spanShift
#print axioms hop
#print axioms fasten
end PortChart.Exit.Boundary
