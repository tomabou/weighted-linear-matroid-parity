import RebuildHistory
/-! Derive the post-history local-cost hypotheses, including when
the initial charged cut list also contains inactive zero cuts. -/
namespace RebuildFamily
open Lean.Grind ParityConnectGate RebuildGeometry RebuildMove RebuildLive
  RebuildGraft RebuildBorder RebuildBorderShape RebuildHistory RebuildPrices
variable {F P : Type} [Field F] [IntModule P]

def Comparable (s : State F P) (J : Nat) :=
  ∀ k ∈ s.cs, Below s.w.S k J ∨ Below s.w.S J k ∨
    ∀ x, s.w.S k x = true → s.w.S J x = false

def Known (s : State F P) (J : Nat) :=
  ∀ k ∈ s.cs, s.p.q k ≠ 0 → k ≠ J → Below s.w.S k J → k ∈ s.w.keys

variable {s b : State F P} {e : Op P} {es : List (Op P)} {J k v : Nat}

theorem newKnown (a : Border s b k) (inOld : Known s J) : Known b J := by
  intro j m nz ne lower
  rcases List.mem_cons.mp (a.charged.mem_iff.mp m) with rfl|old
  · exact member a.toExt
  rw [a.oldQ _ old] at nz
  rw [a.cuts] at lower
  exact embed a.toExt (inOld j old nz ne lower)

theorem oldKnown (a : Border s b k) (inNew : Known b J) : Known s J := by
  intro j m nz ne lower
  have inB := a.charged.mem_iff.mpr (List.mem_cons_of_mem _ m)
  have nonzero : b.p.q j ≠ 0 := by rw [a.oldQ _ m]; exact nz
  have contained : Below b.w.S j J := by rw [a.cuts]; exact lower
  have n := (List.nodup_cons.mp (a.charged.nodup_iff.mp b.nd)).1
  have distinct : j ≠ k := fun eq => n (eq ▸ m)
  exact (List.mem_cons.mp (a.keys.mem_iff.mp (inNew _ inB nonzero ne contained))).resolve_left distinct

theorem known (r : Run s es b) (initial : Known s J) : Known b J := by
  induction r with
  | nil => exact initial
  | cons e _ ih =>
    apply ih
    cases e with
    | graft => exact initial
    | add a => exact newKnown a initial
    | drop a => exact oldKnown a initial
    | charge l δ =>
      intro j m nz ne low
      dsimp only [paid] at *
      rw [newCut _ l] at nz
      split at nz
      · rename_i eq
        subst j; exact l.root
      split at nz
      · rename_i member; exact l.known member
      exact initial j m nz ne low

theorem comparable (r : Run s es b) (order : ∀ e ∈ es, protects s.w.S J e)
    (initial : Comparable s J) : Comparable b J := by
  induction r with
  | nil => exact initial
  | cons e _ ih =>
    apply ih
    · intro y m
      rw [(fixed e).1]
      exact order y (List.mem_cons_of_mem _ m)
    have cur := order _ List.mem_cons_self
    cases e with
    | graft | charge => exact initial
    | add a =>
      intro j hj
      rw [a.cuts]
      rcases List.mem_cons.mp (a.charged.mem_iff.mp hj) with rfl|m
      · exact cur.elim (fun x => .inl x.2) (fun d => .inr (.inr d))
      exact initial _ m
    | drop a =>
      intro j hj
      have h := initial j (a.charged.mem_iff.mpr (List.mem_cons_of_mem _ hj))
      rw [a.cuts] at h
      exact h

theorem recurrent (r : Run s es b) (order : ∀ e ∈ es, protects s.w.S J e)
    (f : Waiting s J v) (lam : Comparable s J) (active : Known s J) :
    ∃ X Y, Live b J v X Y ∧
      RebuildMove.cost b.w (localKeys b.w b.cs J) (X++Y) b.p = 0 :=
  localize r order f (comparable r order lam) (known r active)

#print axioms newKnown
#print axioms oldKnown
#print axioms known
#print axioms comparable
#print axioms recurrent
end RebuildFamily
