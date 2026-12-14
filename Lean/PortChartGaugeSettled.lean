import PortChartGaugeFactor

/-! For a nonmaximal key the entering origin contains twice the price of its strict ancestors. At a maximal key this contribution vanishes. Settled local dictionaries therefore imply the public Dormant interface. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {i j k l r t b d : Nat}


namespace Exit
open ForestLine.Executable (Book Desk Fork Cutout Clip)
open ParityProgressWitness (height)
open ParityPivotDual (col)
open ParityOptimal (pop_append dummy_price)
variable {a : Desk F P} {mark : Nat → Option Nat} {c : Cutout}

open ParityGuard (Role move)
open ParityShieldPort (depth)
open ForestLine (Touch)
open ForestLine.Executable (Frontline)
variable {w : Books P} {δ : Lex P}

open ForestLine.Executable.Desk (Response)
open ParityGuard (Closed)
open ParityDefect (single defect)
variable {s z y : Frontline F P} {u₁ u₂ : Books P} {response : Response}

namespace Reopen
open ParityConnectGate (Below Laminar)
open ForestLine.Executable (Roster)
variable {g : ForestLine.Executable.Shelf F}

namespace Gauge
open ForestLine.Executable (Shelf)
open ForestLine.CutShear (triangle shifted)
open ParityProjection (perform turn clears)
open ParityTight (sep_symm)
variable {routes : Nat→List Nat} {origin : Lex P} {x y : Nat}

def ancestorPay (w : Books P) (k : Nat) := depth w.sets w.q w.cs (bud w k)

def start (w : Books P) (k : Nat) :=
  -H w (bud w k)-(ancestorPay w k+ancestorPay w k)

def place (w : Books P) (k j : Nat) : Prop := w.sets k (2*j)=true

/-- Intrinsic digit and price data. The only shelf datum is the real
basis list, which determines the orientation of coefficient signs. -/
structure Local (sc : Scalars P) (u : Input F P) (B : List Nat) (w : Books P)
    (routes : Nat→List Nat) (k : Nat) : Prop where
  inner : ∀ i∈routes k,w.sets k i=true
  occupied : ∃ i,i∈routes k
  node : ∃ n : ForestChain.Node Nat (List.range (grand u)) (place w k),
      (∀ i,n.live i ↔ i∈routes k) ∧ n.Normal (ForestLine.coeff B) ∧
      n.Price sc (H w) (start w k)

def Settled (sc : Scalars P) (u : Input F P) (g : Tray F) (w : Books P)
    (routes : Nat→List Nat) (k : Nat) : Prop :=
  Local sc u g.B w routes k ∧
    ∀ i,w.sets k i=true → exposed g w k i → i∈routes k

variable (v : Vault sc u g w)
include v

theorem ancestors (m : k∈w.cs) (n : l∈w.cs) :
    w.sets l (bud w k)=true ↔ k≠l ∧ Below w.sets k l := by
  refine ⟨?_,fun h=>inside v m n h.1 h.2 (cabin_iff.mpr (.inr rfl))⟩
  intro yes
  have ne : k≠l := by
    intro eq;subst l;exact Bool.false_ne_true ((exclusive v m).1.symm.trans yes)
  refine ⟨ne,?_⟩
  have t := (shared v m n ne).symm.trans yes
  rcases v.top.lam k m l n with h|h|no
  · exact h
  · exact False.elim (Bool.false_ne_true ((exclusive v m).1.symm.trans (h _ yes)))
  exact False.elim (Bool.false_ne_true ((no _ (exclusive v m).2).symm.trans t))

theorem topStart (t : Top w k) : start w k= -H w (bud w k) := by
  have z : ancestorPay w k=0 := by
    suffices ∀ xs,xs⊆w.cs→depth w.sets w.q xs (bud w k)=0 from this _ (fun _ e=>e)
    intro xs
    induction xs with
    | nil => intro; rfl
    | cons l ls ih =>
      intro sub
      rw [depth,outside v t (sub List.mem_cons_self),
        ite_eq_right Bool.false_ne_true,ih (fun _ m=>sub (List.mem_cons_of_mem _ m))]
      grind
  rw [start,z]
  grind only

theorem dormant (good : ∀ k∈w.cs,Settled sc u g w routes k) : Dormant sc u g w routes := by
  refine ⟨fun _ t=>(good _ t.1).1.inner,fun _ t=>(good _ t.1).1.occupied,
    fun _ t i j mi out hit=>(good _ t.1).2 i mi ⟨j,out,hit⟩,?_⟩
  intro k t
  have sub : ∀ j,place w k j → region u w k j := by
    intro j m
    have eq := (headKey_iff v (i:=2*j)).mpr ⟨t,cabin_iff.mpr (.inl m)⟩
    rw [region,block,eq]
  obtain ⟨n,l,h,x⟩ := (good k t.1).1.node
  exact ⟨n.region sub,l,n.regionNormal sub h,
    n.regionPrice sub x (fun _ _=>rfl) (topStart v t).symm⟩

#print axioms ancestors
#print axioms topStart
#print axioms dormant
end Gauge
end Reopen
end Exit
end PortChart

