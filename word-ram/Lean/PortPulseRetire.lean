import PortPulseTokens
import PortClipBook
import PortArmRetire

/-! Group the actual row/column releases following a birth. Every pair
consumes two distinct absorbed-child lanes; neither is reused by the item
which inserted the preceding rank-one update. -/
namespace PortPulseRetire
open Lean.Grind ParityMachine ParityCode
open PortBill (physical lines cost)
open PortLedger (Record Valid created)
open PortFreshPairs (demand)
open PortPrefix (Book Extends Certified size diff spent)
open PortClip (Linked Renew append)
open PortPivotBook (held)
open PortRankLedger (Added Billed)
open FiveStore (Store Op)
open FiveStoreBudget (credit adds tick)
open PortChart.Exit.Sweeper.Evict (Trace)
open PortTrace (Schedule)
open FiveBound (width)
open PhaseMachine (Bill)

set_option maxHeartbeats 900000
set_option maxRecDepth 4000
variable {F P : Type} {u : Input F P} {i d n m k j j₁ j₂ c : Nat}
    {z₀ z₁ : Record} {s s₁ s₂ z : Store F} {v : Book F P} {o : Op F}
    {ds : List Nat} {bill : Bill}

def retired (v : Book F P) (ds : List Nat) (j : Nat) : Book F P :=
  {v with log:={v.log with edits:=v.log.edits++ops F ds}, resets:=v.resets+j}

theorem stop (v : Book F P) : retired v [] 0=v := by
  simp [retired,ops]

theorem next (v : Book F P) (ds : List Nat) (d j₁ j₂ k : Nat) :
    retired v (d::ds) (j₁+j₂+k) =
      retired (append (append v (.retireRow d) j₁) (.retireCol d) j₂) ds k := by
  simp [retired,append,ops,List.append_assoc,Nat.add_assoc]

theorem growth (v : Book F P) (ds : List Nat) (j : Nat) :
    Extends v (retired v ds j) ∧ size (retired v ds j)=size v+2*ds.length := by
  refine ⟨⟨rfl,⟨ops F ds,rfl⟩,List.prefix_refl _,List.prefix_refl _,List.prefix_refl _⟩,?_⟩
  simp only [retired,size,List.length_append,len];omega

variable [Field F] [DecidableEq F]

inductive Edits (n : Nat) : Store F → Book F P → List Nat → Store F → Book F P → Prop
  | stop (s : Store F) (v : Book F P) : Edits n s v [] s v
  | step {s s₁ s₂ z : Store F} {v v₁ v₂ w : Book F P} {ds : List Nat} {d j₁ j₂ : Nat}
      (ra : Added n v v₁ s (.retireRow d))
      (rr : tick (width n) s (.retireRow d)=some (s₁,j₁))
      (ca : Added n v₁ v₂ s₁ (.retireCol d))
      (cr : tick (width n) s₁ (.retireCol d)=some (s₂,j₂))
      (tail : Edits n s₂ v₂ ds z w) : Edits n s v (d::ds) z w

theorem actual (t : Trace (width n) s ds z j) (old : held n v s) :
    held n (retired v ds j) z ∧ Edits n s v ds z (retired v ds j) := by
  induction t generalizing v with
  | stop => rw [stop];exact ⟨old,.stop _ _⟩
  | next row col _ ih =>
    obtain ⟨ra,r⟩ := PortClip.receipt old row
    obtain ⟨ca,c⟩ := PortClip.receipt r col
    rw [next]
    obtain ⟨final,moves⟩ := ih c
    exact ⟨final,.step ra row ca col moves⟩

variable [IntModule P] [LE P] [DecidableLE P] [DecidableEq P]

def Route (u : Input F P) (v : Book F P) (z₀ z₁ : Record) : Prop :=
  ∃ h : Schedule (lines u.m u.n) (physical u.n) v.log,h.record=z₁ ∧ Vacant h (edge z₀)

theorem normal (h : Renew u v z₀ z₁) (valid : Valid (lines u.m u.n) z₁)
    (up : demand z₁=demand z₀+1) (same : z₁.start=z₀.start)
    (one : credit o=1) (j : Nat) : Route u (append v o j) z₀ z₁ := by
  obtain ⟨b,eq⟩ := h.linked
  subst z₀
  exact ⟨PortBirth.issue b valid same (h.up up) h.grow o one,rfl,unspent _ _ _ _ _ _ _⟩

theorem source (h : Renew u v z₀ z₁) (valid : Valid (lines u.m u.n) z₁)
    (up : demand z₁=demand z₀+1) (same : z₁.start=z₀.start) :
    Route u v z₀ z₁ := by
  obtain ⟨b,eq⟩ := h.linked
  subst z₀
  have more : created b.record≤created z₁ := by have := h.up up;omega
  exact ⟨PortBirth.rebind b valid same more h.grow,rfl,stock b⟩

theorem Route.booked (h : Route u v z₀ z₁) (space : edge z₀+ds.length≤edge z₁) (j : Nat) :
    Linked u (retired v ds j) z₁ := by
  obtain ⟨b,eq,idle⟩ := h
  subst z₁
  exact ⟨release b idle ds space,rfl⟩

theorem Route.close (h : Route u v z₀ z₁) (space : edge z₀+ds.length≤edge z₁)
    (old : held u.n v s) (t : Trace (width u.n) s ds z j) :
    Linked u (retired v ds j) z₁ ∧ held u.n (retired v ds j) z ∧
      Certified u.m u.n (retired v ds j) ∧ Edits u.n s v ds z (retired v ds j) := by
  have link := h.booked space j
  obtain ⟨paid,moves⟩ := actual t old
  exact ⟨link,paid,link.certified paid,moves⟩

#print axioms actual
#print axioms normal
#print axioms source
#print axioms Route.close
end PortPulseRetire
