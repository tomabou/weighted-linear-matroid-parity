import ForestValues
import ForestRanked

/-!
Produce the actual local outlet data for every active block.
For a root the notional entrance serves only as the zero-price
normalization; for a nonroot, the entrance is the computed bud
or the gate opposite the sending endpoint.
-/
namespace ForestLine.Post
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ForestChain ForestLine.Executable ParityRoute ParityUnits

def box {A : Nat → Prop} {ls : List Nat} (n : Node Nat ls A) (d : Nat)
    (free : ¬ n.live d) (b : Int) : Piece Nat ls where
  h := fun x => if x = d then -b else code (n.tag x) ls + b
  area := A
  stem := d
  ports := n.live
  forward := true
  gate := d
  proof := {
    dig := n.tag
    free := free
    size := fun x hx => (n.good x hx).small
    nonzero := by
      intro x hx
      obtain ⟨i,hi⟩ := (n.good _ hx).live
      exact ⟨i,((n.good _ hx).used _ hi).2.1,hi⟩
    support := fun x hx i _ ne => ((n.good x hx).used i ne).1
    sum := by
      intro x hx
      rw [ite_eq_left rfl,ite_eq_right (show x ≠ d from fun e => free (e ▸ hx))]
      omega
    unique := by
      intro x y hx hy eq
      apply n.sep x y hx hy
      intro i
      by_cases a : i ∈ ls
      · exact eq i a
      have z (x : Nat) (hx : n.live x) : n.tag x i = 0 := Classical.byContradiction
        (fun ne => a ((n.good x hx).used i ne).2.1)
      rw [z _ hx,z _ hy]
  }

theorem boxReady {A : Nat → Prop} {ls : List Nat} {n : Node Nat ls A} {d x : Nat}
    {free : ¬ n.live d} {b a : Int} (hx : n.live x) (v : a = code (n.tag x) ls + b) :
    let p := box n d free b
    Sends p x ∧ a = p.h x ∧ p.h (enter p) + b = 0 := by
  have ne : x ≠ d := fun e => free (e ▸ hx)
  simp only [box,Sends,enter,ite_true,ite_eq_right ne]
  exact ⟨hx,v,by omega⟩

variable {F P : Type} {u : Input F P} {x y k : Nat} {s : Pulse P}

theorem awayBud (hx : k ∈ ids u) : bud u/2 ≠ k := by
  have := realId hx
  unfold bud tip; unfold slot at this; omega

theorem gateId (hk : k ∈ ids u) : Choice.gateAt u s k / 2 = k := by
  rw [Choice.gateAt,ite_eq_right (realId hk)]
  split <;> omega

theorem chosenGate (hx : x ∈ s.R) (hn : mate x ∉ s.R) (mem : x/2 ∈ ids u) :
    Choice.gateAt u s (x/2) = mate x := by
  rw [Choice.gateAt,ite_eq_right (realId mem)]
  have := partner x
  split
  · rename_i h
    have e : 2*(x/2) ≠ mate x := fun eq => hn (eq ▸ h)
    omega
  rename_i h
  have e : 2*(x/2) ≠ x := fun eq => h (eq.symm ▸ hx)
  omega

def plainNode (B : List Nat) (s : Pulse P) (hk : k ∈ ids u) :
    Node Nat (ids u) (fun i => i = k) where
  live x := x/2 = k ∧ x ≠ Choice.gateAt u s k
  tag _ := digit k (coeff B k)
  good := fun _ _ => (oneGood (B:=B) hk).foot
  sep := by
    rintro x y ⟨a,b⟩ ⟨c,d⟩ _
    have := gateId (s:=s) hk
    omega

variable [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  {w : Certificate u sc t z} {q : Post w} {c : Choice}

theorem notLiveBud (q : Post w) : ¬q.node.live (bud u) :=
  fun hx => (fresh (q.reached _ ((q.exactLive _).mp hx).1).1).2 rfl

noncomputable def contribution (u : Input F P) (sc : Scalars P) (t : ParityInit.Table Nat F)
    (z : Result P) (c : Choice) (s : Pulse P) (k : Nat) :=
  ParityUnits.base (c.chart u t s) (value sc z s) (c.prev u t s k)

open Classical in
noncomputable def boxes (q : Post w) (c : Choice) (s : Pulse P) (k : Nat) :
    Option (Piece Nat (ids u)) :=
  let b := contribution u sc t z c s k
  if k = slot u then some (box q.node (bud u) q.notLiveBud b)
  else if hk : k ∈ ids u then
    if q.lines k then none
    else if src : source t.B k = true then
       some (box (rootNode t.B k hk src) (bud u) (awayBud hk) b)
    else some (box (plainNode t.B s hk) (Choice.gateAt u s k)
      (fun a => a.2 rfl) b)
  else none

theorem usesEq (h : Readout c q) (k : Nat) : c.uses k = true ↔ q.lines k := by
  rw [Choice.uses,decide_eq_true_eq]
  exact (h.chosen.lines k).symm

theorem privateLine (h : Readout c q) {p : Piece Nat (ids u)}
    (boxAt : q.boxes c s k = some p) (i : Nat) (_ : i ∈ ids u) (m : p.area i) :
    c.owner u i = k := by
  unfold boxes at boxAt
  dsimp only at boxAt
  split at boxAt
  · rename_i e
    cases boxAt
    change q.lines i at m
    rw [Choice.owner,ite_eq_left ((usesEq h _).mpr m),e]
  split at boxAt
  · split at boxAt
    · contradiction
    rename_i ex
    split at boxAt <;> cases boxAt <;> change i = k at m <;>
      rw [Choice.owner,ite_eq_right (fun a => ex (m ▸ (usesEq h _).mp a)),m]
  contradiction

#print axioms boxReady
#print axioms awayBud
#print axioms gateId
#print axioms chosenGate
#print axioms notLiveBud
#print axioms usesEq
#print axioms privateLine
end ForestLine.Post
