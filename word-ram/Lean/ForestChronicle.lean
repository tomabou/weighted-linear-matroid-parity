import ForestHit

/-!
Every edge attached after the initial rescan is tight in its actual
price state, and every dial is the first positive event of a closed
state. The chronological relation is closed under both operations.
-/
namespace ForestLine
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ParityBud ParityGuard ForestLine.Executable
variable {F P : Type} {u : Input F P}

namespace Executable
def attach (s : Pulse P) (g : Nat) : Pulse P :=
  { s with R := mate g :: s.R, L := s.L.erase (g/2) }
end Executable

namespace Post
variable [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  {w : Certificate u sc t z} {x y g : Nat} {q : Post w}
  {c : Choice} {s : Pulse P} {δ : Lex P}

theorem Market.attach (m : q.Market s) (hg : g/2 ∈ s.L) :
    q.Market (Executable.attach s g) := by
  have ne : mate g ∉ s.R := fun h =>
    (m.pattern.axes _ h).2 ((partner g).1.symm ▸ hg)
  refine ⟨?_,List.nodup_cons.mpr ⟨ne,m.nodup⟩,m.elapsed,m.rates,m.fixed,m.height,m.dummy,
    m.nonneg,m.feasible,m.ledger⟩
  rw [show send (Executable.attach s g) = (fun y => send s y ∨ y = mate g) by
    funext y; simp [send,Executable.attach,or_comm]]
  exact m.pattern.add hg

theorem Market.unseen (m : q.Market s) (hx : x/2 ∈ s.L) :
    (q.view s).role x = .idle := by
  obtain ⟨hi,ex⟩ := m.pattern.idle _ hx
  have no : ¬q.positive (send s) x := by
    rintro (sx|inside)
    · exact (m.pattern.axes _ sx).2 hx
    exact ex ((q.interiorReal hi).mp inside)
  change q.duty (send s) s.L x = _
  rw [duty,ite_eq_right no,ite_eq_left hx]

inductive Chronicle (q : Post w) (c : Choice) : Pulse P → Prop where
  | seed (v : ParityPriceEvent.Valid u sc t) (h : Readout c q) :
      Chronicle q c (Executable.start u t z c)
  | dial {s : Pulse P} {δ : Lex P} (prev : Chronicle q c s) (d : q.Dial s δ) :
      Chronicle q c (q.increase s δ)
  | attach {s : Pulse P} {x g : Nat} (prev : Chronicle q c s) (hit : q.Hit s x g)
      (hg : g/2 ∈ s.L) : Chronicle q c (Executable.attach s g)

#print axioms Market.attach
#print axioms Market.unseen

namespace Chronicle
variable (ch : q.Chronicle c s)
include ch

theorem market : q.Market s := by
  induction ch with
  | seed v h => exact startMarket h v
  | dial _ d _ => exact d.market
  | attach _ _ hg ih => exact ih.attach hg

theorem idleHeight (hx : x/2 ∈ s.L) : s.h x = z.h x := by
  induction ch with
  | seed v h =>
    have m := startMarket h v
    have real := (m.pattern.idle _ hx).1
    rw [startEq h]
    exact q.oldHeight real
  | @dial s δ prev d ih =>
    change x/2 ∈ s.L at hx
    change move ((q.view s).role x) (s.h x) δ = _
    rw [prev.market.unseen hx,move,ih hx]
  | attach _ _ _ ih => exact ih (List.erase_subset hx)

theorem before (f : q.Hit s x y) : 0 < s.time := by
  induction ch generalizing x y with
  | seed v h =>
    have initial := q.closedFrame (q.atStop v h.chosen.ready)
    have no : ParityGuard.Closed (q.view (Executable.start u t z c)) q.table := by
      rw [startEq h]
      exact initial
    have a := f.live
    have b := f.target
    have m := startMarket h v
    have px : (q.view (Executable.start u t z c)).role x = .plus :=
      q.plusAt.mpr (.inl a)
    have py : (q.view (Executable.start u t z c)).role y = .plus ∨
        (q.view (Executable.start u t z c)).role y = .idle :=
      b.imp (fun h => q.plusAt.mpr (.inl h)) (fun hy => m.unseen hy)
    have d := f.different
    have rev : q.between y x := ⟨d.1.symm,fun e => d.2 e.symm⟩
    have eq := f.height
    have a' := (q.separate (R:=send (Executable.start u t z c))
      (L:=(Executable.start u t z c).L)).mpr d
    have b' := (q.separate (R:=send (Executable.start u t z c))
      (L:=(Executable.start u t z c).L)).mpr rev
    rcases f.tight.1 with nz|nz
    · exact (nz (no _ _ a' (py.elim (fun h => .inl ⟨px,h⟩)
        (fun h => .inr (.inl ⟨px,h⟩))) eq)).elim
    exact (nz (no _ _ b' (py.elim (fun h => .inl ⟨h,px⟩)
      (fun h => .inr (.inr ⟨h,px⟩))) (by rw [AddCommMonoid.add_comm]; exact eq))).elim
  | @dial s δ prev d _ =>
    change 0 < s.time + δ
    have := prev.market.elapsed
    have := d.positive
    grind
  | attach _ hit _ ih => exact ih hit
#print axioms market
#print axioms idleHeight
#print axioms before

end Chronicle
end Post
end ForestLine
