import PortChartBoundaryException
/-! A correction supported on a single parent tip supplies an
alternative one-sided, nonzero contraction at that tip. -/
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

open ForestLine.CutShear (triangle)
open ParityTight (sep_symm)

theorem termApart (nz : mix xs ys α β N≠0) (notY : t∉ys)
    (forced : ∀i∈xs,α i≠0→∀r∈ys,β r≠0→N i r≠0→i=t ∨ r=t) :
    t∈xs ∧ α t≠0 ∧ lin ys (fun r=>β r*N t r)≠0 := by
  obtain ⟨i,mi,nα,term⟩:=occurs nz
  obtain ⟨r,mr,nb,n⟩:=occurs term
  have same:=(forced _ mi nα _ mr nb n).resolve_right (fun e=>notY (e ▸ mr))
  subst i
  exact ⟨mi,nα,term⟩

theorem narrow (nz : mix xs ys α β N≠0) (apart : t∈xs→t∈ys→False)
    (forced : ∀i∈xs,α i≠0→∀r∈ys,β r≠0→N i r≠0→i=t ∨ r=t) :
    (t∈xs ∧ α t≠0 ∧ lin ys (fun r=>β r*N t r)≠0) ∨
    (t∈ys ∧ β t≠0 ∧ lin xs (fun i=>α i*N i t)≠0) := by
  by_cases p : t∈ys
  · rw [mixSwap] at nz
    exact .inr (termApart nz (fun m=>apart m p)
      (fun _ mr nr _ mi ni n=>(forced _ mi ni _ mr nr n).symm))
  exact .inl (termApart nz p forced)

theorem onlyTerm (t : Nat) (β : Nat→F) (N : Nat→Nat→F) :
    mix [t] ys (fun _=>1) β N=lin ys (fun r=>β r*N t r) := by
  unfold mix
  rw [cons_lin]
  change (1:F)*_ + 0=_
  grind only

theorem outsideTrue (nz : leftAway b j x i≠0) : leftCoeff b x i≠0 := by
  unfold leftAway at nz
  split at nz
  · exact (nz rfl).elim
  exact nz

theorem outsideFalse (nz : rightAway b j x i≠0) : rightCoeff b x i≠0 := by
  unfold rightAway at nz
  split at nz
  · exact (nz rfl).elim
  exact nz

include a pkt
theorem spinOut (mx : x∈(B).src) (my : y∈(B).beforeCols++(B).T)
    (xt : x≠t) (yt : y≠t)
    (fee : (B).amount x y=v x+v y)
    (nz : mix (B).target (contraZone (B)) (leftAway (B) j x)
      (rightAway (B) l y) (reflected (B) M)≠0)
    (force : ∀i∈(B).target,leftAway (B) j x i≠0→∀r∈contraZone (B),
      rightAway (B) l y r≠0→reflected (B) M i r≠0→i=t ∨ r=t) :
    ((B).amount t y=amt (B) v t + v y ∧
      mix [t] (contraZone (B)) (fun _=>1) (rightRay (B) l y) (reflected (B) M)≠0) ∨
    ((B).amount x t=v x+amt (B) v t ∧
      mix (B).target [t] (leftRay (B) j x) (fun _=>1) (reflected (B) M)≠0) := by
  have nn : ∀k∈(B).cs,0≤(B).p k:=fun _ m=>(a.paid _ m).1
  rcases narrow nz oppositeBanks force with ⟨mt,na,term⟩|⟨mt,nb,term⟩
  · left
    have nα:=outsideTrue na
    obtain ⟨r,mr,nb,n⟩:=occurs term
    have eq:=traceCost a pkt mx my fee mt nα mr (outsideFalse nb) n
    constructor
    · have t₁:=triangle (S:=(B).zones) nn x t y
      have t₂:=triangle (S:=(B).zones) nn t r y
      have sy:=sep_symm (B).zones (B).p (B).cs r y
      have e₁:=eq.left;have e₂:=eq.middle;have e₃:=eq.right
      unfold Proposal.amount at fee ⊢
      grind only
    rw [onlyTerm]
    have miss:=((rowProject mx nα).resolve_left xt.symm).1
    have law:=fullColumn a.annotation pkt my mt
    rw [rightCoeff,ite_eq_right yt.symm,ite_eq_right miss] at law
    intro zero
    apply term
    have e : lin (contraZone (B)) (fun r=>rightRay (B) l y r*reflected (B) M t r) +
        lin (contraZone (B)) (fun r=>rightAway (B) l y r*reflected (B) M t r) =
        lin (contraZone (B)) (fun r=>rightCoeff (B) y r*reflected (B) M t r) := by
      rw [←lin_add]
      apply congr_lin
      intro r _
      unfold rightRay rightAway
      split <;> grind only
    rw [zero,law] at e;grind only
  right
  have nβ:=outsideFalse nb
  obtain ⟨i,mi,na,n⟩:=occurs term
  have eq:=traceCost a pkt mx my fee mi (outsideTrue na) mt nβ n
  constructor
  · have t₁:=triangle (S:=(B).zones) nn x t y
    have t₂:=triangle (S:=(B).zones) nn x i t
    have sy:=sep_symm (B).zones (B).p (B).cs t y
    have e₁:=eq.left;have e₂:=eq.middle;have e₃:=eq.right
    unfold Proposal.amount at fee ⊢
    grind only
  rw [mixSwap,onlyTerm]
  have miss:=((fromRight _ mt nβ).resolve_left yt.symm).1
  have law:=fullRow pkt mx mt
  have lt : leftCoeff (B) x t=0 := by rw [leftCoeff,column,ite_eq_left miss,ite_eq_right xt.symm]
  rw [lt] at law
  intro zero
  apply term
  have e : lin (B).target (fun i=>leftRay (B) j x i*reflected (B) M i t) +
      lin (B).target (fun i=>leftAway (B) j x i*reflected (B) M i t) =
      lin (B).target (fun i=>leftCoeff (B) x i*reflected (B) M i t) := by
    rw [←lin_add]
    apply congr_lin
    intro r _
    unfold leftRay leftAway
    split <;> grind only
  rw [zero,law] at e;grind only

#print axioms termApart
#print axioms narrow
#print axioms onlyTerm
#print axioms outsideTrue
#print axioms outsideFalse
#print axioms spinOut
end PortChart.Exit.Boundary
