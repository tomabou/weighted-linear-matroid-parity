import PortChartBoundaryBill
import BoardPageMateOnly
import BoardPageOld
/-! If a supported installed row leaves an old direct child but stays
in the parent, its projected old contact also stays in the parent,
except for the fresh tip of that parent. -/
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


include a mk
theorem country (r₀ : Origin (B) side x x none)
    (s₀ : Origin (B) (!side) i z d)
    (d₀ : Child (W) j k) (xi : (W).sets j x=true)
    (into : (B).zones k i=true) (out : (B).zones j i=false)
    (nt : i≠tip (R₀) k) (hit : panel (B) side x i≠0) :
    (W).sets k z=true ∧ ∀ f∈(B).new,d=some f→(B).zones f z=true := by
  rw [←oldMask a s₀ k]
  have ann:=a.annotation
  have X: (B).zones j x=true:=(oldMask a r₀ j).trans xi
  rw [picture ann r₀ s₀] at hit
  have allowed : allows (B) i d x=true := by
    split at hit
    · next h₀=>exact h₀.2
    contradiction
  cases s₀ with
  | first => exact ⟨into,fun _ _ eq=>by contradiction⟩
  | @copy f mf =>
    have ne : f≠k := fun eq=>by subst f; exact nt (firstCell ann mk into)
    have fk:=below ann (ports ann mk).mem mf ne into
    have ff:=(ports ann mf).mem
    have outF : (B).zones f (copies (B) (!side) f)=false := by
      apply Bool.eq_false_iff.mpr
      intro ins
      have z' : (B).zones f x=true := (_root_.of_decide_eq_true allowed).symm.trans ins
      rcases ann.scan.lam _ d₀.key _ ff with jf|fj|nj
      · have q:=(d₀.direct _ ff (afterLow a d₀.key jf)
          (afterLow a ff fk)).resolve_right ne
        subst f
        rw [out] at ins; contradiction
      · exact Bool.false_ne_true (out.symm.trans (fj _ ins))
      exact Bool.false_ne_true ((nj _ X).symm.trans z')
    have sh:=splitMasks ann mf (!side)
    have atF : (B).zones f (shadow (B) (!side) f)=true := by
      cases v₁:(B).zones f (shadow (B) (!side) f)
      · exact (sh (outF.trans v₁.symm)).elim
      rfl
    exact ⟨fk _ atF,fun _ _ eq=>by injection eq with eq;rw [←eq];exact atF⟩

theorem escape (s₀ : Origin (B) side i y d)
    (srcOn : ∀ f∈(B).new,d=some f→(B).zones f y=true)
    (e₀ : Child (W) l k) (yi : (W).sets l y=true)
    (into : (B).zones k i=true) (out : (B).zones l i=false)
    (nt : i≠tip (R₀) k) : h.crossSite l y := by
  have ann:=a.annotation
  have Y: (B).zones l y=true:=(oldMask a s₀ l).trans yi
  cases s₀ with
  | first => rw [out] at Y; contradiction
  | @copy f mf =>
    have ne : f≠k := fun eq=>by subst f; exact nt (firstCell ann mk into)
    have fk:=below ann (ports ann mk).mem mf ne into
    have ff:=(ports ann mf).mem
    by_cases q:f=l
    · subst f;exact shadowSite a mf out
    rcases ann.scan.lam _ e₀.key _ ff with lf|fl|nl
    · exact (q ((e₀.direct _ ff (afterLow a e₀.key lf)
        (afterLow a ff fk)).resolve_right ne)).elim
    · exact (Bool.false_ne_true (out.symm.trans (labelBelow ann e₀.key mf q fl))).elim
    exact (Bool.false_ne_true ((nl _ Y).symm.trans (srcOn _ mf rfl))).elim

include pkt p
theorem sideEscape (mx : x∈originalList (B) side) (mi : i∈bank (B) (!side))
    (d₀ : Child (W) j k) (e₀ : Child (W) l k) (ne : j≠l)
    (xi : (W).sets j x=true) (yi : (W).sets l y=true)
    (xy : ((W).wires h.front.desk).edge x y)
    (into : (B).zones k i=true) (out : (B).zones j i=false)
    (exit : (B).zones l i=false) (nt : i≠tip (R₀) k)
    (hit : panel (B) side x i≠0) (fee : (B).amount x i=v x+v i) :
    h.crossSite l y := by
  obtain ⟨z,d,s₀⟩:=originAt mi
  have r₀ : Origin (B) side x x none:=.first mx
  have X: (B).zones j x=true:=(oldMask a r₀ j).trans xi
  have zK:=country a mk r₀ s₀ d₀ xi into out nt hit
  have zOut:=(distance a.annotation d₀.key r₀ s₀ X out hit).2.1
  have eq:=a.contactOnly p (a.visitedFee mk).1 d₀ e₀ ne xi yi xy zK.1
    ((oldMask a s₀ j).symm.trans zOut) (baseWire a pkt d₀.key r₀ s₀ X out hit fee)
  subst z
  exact escape a mk s₀ zK.2 e₀ yi into exit nt

#print axioms country
#print axioms escape
#print axioms sideEscape
end PortChart.Exit.Boundary
