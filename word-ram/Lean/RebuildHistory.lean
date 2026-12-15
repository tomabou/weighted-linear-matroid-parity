import RebuildExchange

/-!
# Recurrent witness transport through an arbitrary interleaving
There is no axiom stating that an elementary operation preserves a
witness: the four cases are proved from the underlying transformations.
A single history can be used simultaneously for every surviving parent
and every original endpoint in that parent.
-/
namespace RebuildHistory
open Lean.Grind ParityConnectGate RebuildGeometry RebuildMove RebuildLive
  RebuildGraft RebuildBorder RebuildExchange
variable {F P : Type} [Field F] [IntModule P]

inductive Op (P : Type) where
  | graft (child sender : Nat)
  | add (k : Nat)
  | drop (k : Nat)
  | charge (H : Nat) (ks : List Nat) (δ : P)

inductive Edit : State F P → Op P → State F P → Prop where
  | graft {s : State F P} {k : Nat} (r : Nat) (hk : k ∈ s.w.keys) :
      Edit s (.graft k r) (RebuildGraft.graft s k r)
  | add {s b : State F P} {k : Nat} (e : Border s b k) : Edit s (.add k) b
  | drop {s b : State F P} {k : Nat} (e : Border s b k) : Edit b (.drop k) s
  | charge {s : State F P} {H : Nat} {ks : List Nat}
      (l : Layer s.w H ks) (δ : P) : Edit s (.charge H ks δ) (paid s H ks δ)

inductive Run : State F P → List (Op P) → State F P → Prop where
  | nil (s : State F P) : Run s [] s
  | cons {s b d : State F P} {e : Op P} {es : List (Op P)}
      (head : Edit s e b) (tail : Run b es d) : Run s (e::es) d

def Nested (S : Nat → Nat → Bool) (k J : Nat) :=
  (k ≠ J ∧ Below S k J) ∨ ∀ i, S k i = true → S J i = false

def protects (S : Nat → Nat → Bool) (J : Nat) : Op P → Prop
  | .graft k _ | .add k => Nested S k J
  | .drop k => k ≠ J ∧ Nested S k J
  | .charge H _ _ => Below S H J ∨ ∀ i, S H i = true → S J i = false

variable {s b d : State F P} {e : Op P} {es : List (Op P)} {J v : Nat}

theorem fixed (a : Edit s e b) : b.w.S = s.w.S ∧ b.w.G = s.w.G := by
  cases a with
  | graft | charge => exact ⟨rfl,rfl⟩
  | add t => exact ⟨t.cuts,t.real⟩
  | drop t => exact ⟨t.cuts.symm,t.real.symm⟩

theorem step (a : Edit s e b) (p : protects s.w.S J e)
    (f : Waiting s J v) : Waiting b J v := by
  obtain ⟨X,Y,l⟩ := f
  cases a with
  | graft r hk => exact ⟨_,_,RebuildGraft.live l r hk p⟩
  | add t => exact RebuildExchange.extend t p l
  | drop t =>
    have parent := t.keys.mem_iff.mp l.1.foot.parent
    have still := (List.mem_cons.mp parent).resolve_left (Ne.symm p.1)
    have nested := p.2
    rw [t.cuts] at nested
    exact RebuildExchange.retire t still nested l
  | charge q δ => exact ⟨_,_,moveLive l q p δ⟩

theorem survive (r : Run s es b) (order : ∀ e ∈ es, protects s.w.S J e)
    (f : Waiting s J v) : Waiting b J v := by
  induction r with
  | nil => exact f
  | cons e _ ih =>
    apply ih _ (step e (order _ List.mem_cons_self) f)
    intro y m
    rw [(fixed e).1]
    exact order y (List.mem_cons_of_mem _ m)

/-- This conclusion concerns the actual post-history matrix b.M. -/
theorem localize (r : Run s es b) (order : ∀ e ∈ es, protects s.w.S J e)
    (f : Waiting s J v)
    (lam : ∀ k ∈ b.cs, Below b.w.S k J ∨ Below b.w.S J k ∨
      ∀ x, b.w.S k x = true → b.w.S J x = false)
    (covered : ∀ k ∈ b.cs, b.p.q k ≠ 0 → k ≠ J → Below b.w.S k J → k ∈ b.w.keys) :
    ∃ X Y, Live b J v X Y ∧
      RebuildMove.cost b.w (localKeys b.w b.cs J) (X++Y) b.p = 0 := by
  obtain ⟨X,Y,h⟩ := survive r order f
  exact ⟨X,Y,h,(gapLocal h.1.foot b.p.a lam covered).trans h.1.gap⟩

#print axioms fixed
#print axioms step
#print axioms survive
#print axioms localize
end RebuildHistory
