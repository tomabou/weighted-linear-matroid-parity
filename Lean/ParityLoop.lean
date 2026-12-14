import ParityDecode
import ParityInitBest

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
/-!
Reference iteration with no fallback, no already sorted output or
certificate. The controller obligation is local and restricted to
nonterminal states. This theorem is about correctness only. Cost and
a finite uniform program are separate.
-/
namespace ParityLoop
open Lean.Grind ParityCode ParityLayout ParityBridge ParityBud ParityTerminal
  ParityDefect ParityPad ParityUnperturb ParityCollision ParityDecode

variable {F P Q : Type} [Field F] [DecidableEq F] [IntModule Q] [LE Q] [LT Q]
  [DecidableEq Q] [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q]
  {u : Input F P} {B B' : List Nat}
omit [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q] in
def reorderPost (z : Collision u B B' Q) (Y X : List Nat) (pr : B'.Perm Y)
    (pc : z.N'.Perm X) : Collision u B Y Q :=
  { z with N' := X
           slots := { z.slots with labels := { z.slots.labels with
             new := pr.symm.trans z.slots.labels.new
             live := (pr.append pc).symm.trans z.slots.labels.live } } }

variable [IntModule P] [LE P] [DecidableLE P] [DecidableEq P] [LT P]
  [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] (sc : Scalars P)
  (π : Forget Q P)

structure Last (u : Input F P) (sc : Scalars P) (π : Forget Q P) (z : Collision u B B' Q) : Prop where
  part : (ends (lines u)).Perm (B++z.N)
  keys : z.dual.cs = z.old++z.new
  same : ∀ j ∈ z.dual.cs, ∀ e ∈ lines u, z.dual.S j e.1 = z.dual.S j e.2
  prices : ∀ e ∈ lines u, π.map (ParityPivotDual.col (B++(z.D++z.U)) z.dual.h e.1 +
      ParityPivotDual.col (B++(z.D++z.U)) z.dual.h e.2) =
        ParityPenalty.extend (extra u) u.w (penalty u sc) e

def result (u : Input F P) (sc : Scalars P) (B : List Nat) :=
  answer u sc ((lines u).filter (picked B))

theorem exit (z : Collision u B B' Q) (h : Last u sc π z)
    (base : Basis (matrix u) u.rows B) (done : defect B' (lines u) = 0) :
    Approved u (result u sc B') ∧ u.right (result u sc B') := by
  have part := h.part.trans z.slots.labels.live.symm
  obtain ⟨a,b⟩ := reorder part (nd u) done
  let q := reorderPost z _ _ a b
  exact ParityCollision.last q rfl sc π base h.keys (filter_split _ _) h.same h.prices

variable {S : Type}

/-- The semantic driver neither consults an oracle for the final cost
nor enumerates the subsets on a missing transition. -/
def drive (u : Input F P) (sc : Scalars P) (read : S → List Nat) (tick : S → Option S) :
    Nat → S → Option Answer
  | 0, s => if defect (read s) (lines u) = 0 then some (result u sc (read s)) else none
  | k+1, s =>
    if defect (read s) (lines u) = 0 then some (result u sc (read s))
    else (tick s).bind (drive u sc read tick k)

def Solves (u : Input F P) (ans : Option Answer) :=
  ∃ a, ans = some a ∧ Approved u a ∧ u.right a

structure Controller (u : Input F P) (sc : Scalars P) (π : Forget Q P)
    (read : S → List Nat) (tick : S → Option S) (I : S → Prop) : Prop where
  advance : ∀ s, I s → Basis (matrix u) u.rows (read s) → 0 < defect (read s) (lines u) →
    ∃ t, tick s = some t ∧
      ∃ z : Collision u (read s) (read t) Q,
        (defect (read s) (lines u) = 2 → Last u sc π z) ∧
        (After z → (Guarded z → Carried z) → 0 < defect (read t) (lines u) → I t)

variable {read : S → List Nat} {tick : S → Option S} {I : S → Prop}

omit [Field F] [DecidableEq F] [DecidableEq P] [LT P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem finish (s : S) (done : defect (read s) (lines u) = 0) (k : Nat) :
    drive u sc read tick k s = some (result u sc (read s)) := by
  cases k <;> simp [drive,done]

theorem loop (ctrl : Controller u sc π read tick I) (k : Nat) (s : S)
    (inv : I s) (base : Basis (matrix u) u.rows (read s))
    (nz : 0 < defect (read s) (lines u)) (room : defect (read s) (lines u) ≤ 2*k) :
    Solves u (drive u sc read tick k s) := by
  induction k generalizing s with
  | zero => omega
  | succ k ih =>
    obtain ⟨t,link,z,last,back⟩ := ctrl.advance s inv base nz
    obtain ⟨out,_,decrease⟩ := update z base
    rw [drive,if_neg (Nat.ne_of_gt nz),link,Option.bind_some]
    by_cases done : defect (read t) (lines u) = 0
    · rw [finish sc t done]
      exact ⟨_,rfl,exit sc π z (last (by omega)) base done⟩
    have pos := Nat.pos_of_ne_zero done
    exact ih t (back out (preserve z base) pos) out.1 pos (by omega)

variable [DecidableLE Q]
def solve (u : Input F P) (sc : Scalars P) (v : Nat × Nat → Q) (half : Q → Q)
    (init : ParityInit.Table Nat F → S) (read : S → List Nat) (tick : S → Option S) :
    Option Answer :=
  if u.m % 2 = 1 then some none
  else (ParityInit.greedy (matrix u) u.rows (ends (lines u)) (cost v half)).bind
    (fun t => drive u sc read tick (u.m/2) (init t))

theorem correct (v : Nat × Nat → Q) (half : Q → Q) (halves : ∀ a, half a + half a = a)
    (e : ∀ i ∈ lines u, π.map (v i) = ParityPenalty.extend (extra u) u.w (penalty u sc) i)
    (init : ParityInit.Table Nat F → S)
    (load : ∀ q, ParityInit.Valid (matrix u) u.rows (ends (lines u)) (cost v half) q →
      read (init q) = q.B ∧ (0 < defect q.B (lines u) → I (init q)))
    (ctrl : Controller u sc π read tick I) :
    Solves u (solve u sc v half init read tick) := by
  rw [solve]
  split
  next odd =>
    have h := ParityPad.odd u odd
    exact ⟨none,rfl,h,ParityPad.sound u h⟩
  next even =>
    have sub : ends (extra u) ⊆ ends (lines u) := by
      rw [lines,ends_append]; exact List.subset_append_right _ _
    obtain ⟨t,run,h,_⟩ := ParityInitBest.optimal (A:=matrix u) (rs:=u.rows)
      List.nodup_range (nd u) sub (padded u (by omega)) (cost v half)
    rw [lines,run,Option.bind_some]
    obtain ⟨r,beginI⟩ := load t h
    by_cases empty : defect t.B (lines u) = 0
    · rw [finish sc (init t) (r.symm ▸ empty),r]
      obtain ⟨cert⟩ := first u v half halves h empty
      exact ⟨_,rfl,terminal π u sc cert e⟩
    apply loop sc π ctrl _ _ (beginI (Nat.pos_of_ne_zero empty))
    · rw [r]; exact h.basis
    · rw [r]; omega
    rw [r]
    have up : defect t.B (lines u) ≤ t.B.length := defect_le (nd u)
    have size : t.B.length = u.m := by simpa [Input.rows] using h.basis.1
    omega

#print axioms exit
#print axioms finish
#print axioms loop
#print axioms correct
end ParityLoop
