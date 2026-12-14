import BoardFluxChord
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



def Rhs (b : Proposal F (Lex P)) (v : Nat→Lex P) (k x : Nat) (ξ : Lex P)
    (xs : List Nat) (α : Nat→F) :=
  ∀i∈xs,α i≠0→b.zones k i=true ∧ b.amount x i≤ξ-amt b v i

def Null (b : Proposal F (Lex P)) (v : Nat→Lex P) (k x : Nat) (ξ : Lex P)
    (xs : List Nat) (α : Nat→F) (M : Nat→Nat→F) :=
  ∀l∈b.new,Below b.zones l k→b.amount x (tip (reserve b) l)=ξ+amt b v (tip (reserve b) l)→
    Orthogonal xs α (reflected b M) (tip (reserve b) l)

def QuietSide (b : Proposal F (Lex P)) (v : Nat→Lex P) (k x : Nat) (ξ : Lex P)
    (xs : List Nat) (α : Nat→F) (N : Nat→Nat→F) :=
  ∀l∈b.new,Below b.zones l k→b.amount x (tip (reserve b) l)=ξ+amt b v (tip (reserve b) l)→
    Orthogonal xs α N (tip (reserve b) l)

def Direct (w : Books P) (j k : Nat) := j=k ∨ Child w j k

theorem Rhs.ridge (r : Rhs b v k x ξ xs α) :
    Ridge b.amount (amt b v) xs x ξ α :=
  ⟨fun _ m e=>(r _ m e).2⟩

theorem beforeLow (low : Below h.ledger.sets j k) : Below (B).zones j k :=
  fun _ yes=>low _ yes

include a
theorem afterLow (mj : j∈h.ledger.cs) (low : Below (B).zones j k) :
    Below h.ledger.sets j k := by
  intro z on
  have axis := a.phase.base.escrow.loc.scope j mj z on
  have zone := h.ledger.oldZone (a:=h.front.desk) axis
  exact (zone k).symm.trans (low _ ((zone j).trans on))

theorem launchShare (mj : j∈h.ledger.cs) (ml : l∈(B).new) (ne : l≠j) :
    (B).zones j (tip (W) l)=(B).zones j (bud (W) l) :=
  (maskAxis (B) j (currentTip a ml)).symm.trans
    ((Reopen.shared a.vault (currentTag a ml) (a.annotation.rosterOrder.mem_iff.mpr mj) ne).symm.trans
      (maskAxis (B) j (currentBud a ml)))

include mk
theorem keyLow (d : Direct h.ledger j k) : j∈h.ledger.cs ∧ Below (B).zones j k := by
  rcases d with rfl|child
  · exact ⟨(a.visitedFee mk).1,fun _ yes=>yes⟩
  exact ⟨child.key,beforeLow child.below⟩

theorem arcBelow (d : Direct h.ledger j k)
    (shell : (grove a).Shell N) (ml : l∈(B).new)
    (here : (B).zones j i=true) (there₀ : (B).zones k y=true)
    (hit : N i (tip (W) l)≠0) (outside : (B).zones l y=false) :
    Below (B).zones l j := by
  obtain ⟨mj,lo⟩:=keyLow a mk d
  have kc:=(a.visitedFee mk).1
  have lc:=(a.visitedFee ml).1
  have inner : (B).zones j (tip (W) l)=true ∨ (B).zones l i=true := by
    by_cases hi : (B).zones l i=true
    · exact .inr hi
    have v : i=bud (W) l := Classical.byContradiction
      (fun ne=>hit ((shell.sym _ _).trans (shell.front l ml i (Bool.eq_false_iff.mpr hi) ne)))
    have ne : l≠j := by rintro rfl;exact hi here
    exact .inl ((launchShare a mj ml ne).trans (v ▸ here))
  have start : (B).zones l (tip (W) l)=true := (grove a).tip _ ml
  have join : ∃z,(B).zones j z=true ∧ (B).zones l z=true :=
    inner.elim (fun e=>⟨_,e,start⟩) (fun e=>⟨_,here,e⟩)
  obtain ⟨z,iz,jz⟩:=join
  rcases a.annotation.scan.lam j mj l lc with jl|lj|off
  case inr.inl => exact lj
  case inr.inr => exact False.elim (Bool.false_ne_true ((off _ iz).symm.trans jz))
  rcases d with same|child
  · subst j
    exact False.elim (Bool.false_ne_true (outside.symm.trans (jl _ there₀)))
  rcases a.annotation.scan.lam k kc l lc with kl|lk|off
  · exact False.elim (Bool.false_ne_true (outside.symm.trans (kl _ there₀)))
  · rcases child.direct l lc (afterLow a mj jl) (afterLow a lc lk) with rfl|rfl
    · exact fun _ e=>e
    exact False.elim (Bool.false_ne_true (outside.symm.trans there₀))
  exact False.elim (Bool.false_ne_true ((off _ (lo _ iz)).symm.trans jz))
end Boundary


#print axioms Boundary.arcBelow
end PortChart.Exit
