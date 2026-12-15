import ParityGrowth

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
An immediate contraction changes one active entrance from a real
endpoint to a newly allocated bud. Sender digits and parent indices
are unchanged on the live forest.
-/
namespace ImmUnits
open ParityCode ParityGuard ParityBR ParityGrowth ParityUnits ParityBud ParityCollision
variable {F P Q : Type} (u : Input F P) (B : List Nat) (h : Nat → Q)
  (G : Graph Nat) (s : State) (g d : Nat) (c : Chart u B h G) (w : Law u B h G s)
  (f : Frame Nat Nat Q)

structure Compat (u : Input F P) (B : List Nat) (h : Nat → Q) (s : State) (g d : Nat)
    (f : Frame Nat Nat Q) : Prop where
  roles : ∀ i, f.role i = .plus ↔ (frame u B h s).role i = .plus
  heights : ∀ i ∈ ends (lines u), f.h i = h i
  blocks : ∀ i ∈ ends (lines u), f.block i = i/2
  outside : d/2 ≠ g/2
  gate : s.gate (g/2) = g
  link : ∃ r, s.parent (g/2) = some r

variable (b : Compat u B h s g d f)

def entry (s : State) (g d k : Nat) := if k=g/2 then d else s.gate k

include b in
theorem away (k x : Nat) (hx : x/2 = k) (ne : x ≠ s.gate k) : x ≠ entry s g d k := by
  rw [entry]
  split
  · intro e
    have := b.outside
    omega
  · exact ne

def fresh (k : Nat) (hk : k ∈ ids u) (hy : s.gate k / 2 = k)
    (hn : source B k = false) (b : Compat u B h s g d f) : Piece Nat (ledger u) :=
  let o := normPiece c k (s.gate k) hk hy hn
  let price := fun x => if x=entry s g d k then c.value (h (s.gate k))-c.shift else c.value (h x)
  { h := price
    area := o.area
    stem := entry s g d k
    ports := o.ports
    forward := true
    gate := entry s g d k
    proof := ParityNest.rebase o.proof price (entry s g d k)
      (fun e => away u B h s g d f b k _ e.1 e.2 rfl)
      (by
        intro x hx
        have a := away u B h s g d f b k x hx.1 hx.2
        simp [price,o,normPiece,hx.2,a]) }

def part (b : Compat u B h s g d f) (k : Nat) : Option (Piece Nat (ledger u)) :=
  if hk : k ∈ ids u then
    if hs : source B k then some (srcPiece c k hk hs)
    else if hy : s.gate k / 2 = k then
      some (fresh u B h G s g d c f k hk hy (by simp_all) b)
    else none
  else none

def U (w : Law u B h G s) (f : Frame Nat Nat Q) (b : Compat u B h s g d f) : Units f Nat where
  ls := ledger u
  owner := id
  depth := s.depth
  value := c.value
  prev := s.parent
  unit := part u B h G s g d c f b
  privateLine := by
    intro k p e i _ m
    unfold part at e
    split at e
    case isFalse => contradiction
    split at e
    · cases e; exact m
    · split at e
      · cases e; exact m
      · contradiction
  origin := 0
  parent := by
    intro x y sx e
    rw [b.roles] at sx
    have mx := live u B h s x sx
    rw [b.blocks x mx] at e
    obtain ⟨_,_,_,_,sy,lt⟩ := w.ok _ _ e
    rw [b.roles,b.blocks x mx,b.blocks y (live u B h s y sy)]
    exact ⟨sy,lt⟩
  ready := by
    intro x sx
    rw [b.roles] at sx
    have mx := live u B h s x sx
    obtain ⟨hk,hx⟩ := (plus u B h s x).mp sx
    rw [b.blocks _ mx,b.heights _ mx,part,dif_pos hk]
    by_cases hs : source B (x/2) = true
    · rw [dif_pos hs]
      have no : s.parent (x/2) = none := by
        cases e : s.parent (x/2) with
        | none => rfl
        | some v => exact False.elim (by have := (w.ok _ _ e).2.1; grind)
      simp [srcPiece,Sends,enter,no,base]
    · obtain ⟨he,ne⟩ := hx.resolve_left hs
      obtain ⟨r,hr⟩ := Option.ne_none_iff_exists'.mp he
      obtain ⟨_,_,hy,edge,sr,lt⟩ := w.ok _ _ hr
      rw [dif_neg hs,dif_pos hy]
      have z := c.paired _ _ (by rw [hy]; intro e; rw [e] at lt; omega) edge
      have e := away u B h s g d f b (x/2) x rfl ne
      have r₁ := b.heights _ (live u B h s r sr)
      simp [fresh,normPiece,Sends,enter,ne,base,hr,e,r₁]
      omega

theorem inlet (k r : Nat) (p : Piece Nat (ledger u))
    (pr : s.parent k = some r) (hp : (U u B h G s g d c w f b).unit k = some p) :
    entry s g d k = enter p ∧
    ParitySender.receives (U u B h G s g d c w f b) p (entry s g d k) ∧
    p.h (entry s g d k) = c.value (h (s.gate k)) - c.shift := by
  obtain ⟨hk,hs,hy,_⟩ := w.ok k r pr
  change part u B h G s g d c f b k = some p at hp
  rw [part,dif_pos hk,dif_neg (by rw [hs]; decide),dif_pos hy] at hp
  cases hp
  simp [fresh,enter,ParitySender.receives]

#print axioms away
#print axioms inlet
end ImmUnits
