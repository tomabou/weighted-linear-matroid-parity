import BoardSoftRestore
/-!
# Concrete post-clock correction and reopening

`settle` reads current ledger prices after one real tick. The deadline
reader and the placement of the fresh pair use exactly the same rebuilt
logical block. No computation in the definition runs time backwards.
-/
namespace BoardCalendar.Log
open Lean.Grind ParityCode ParityGuard ParityPrice ForestLine.Executable
  RebuildGeometry RebuildLive RebuildRetire RebuildMachine RebuildBorderShape
  RebuildBorder RebuildDropDual RebuildGraftDual BoardWalk
open RebuildMove (bud tip)
variable {F P : Type} [Field F] [IntModule P] {s z : Log F P}
  {b : RebuildLive.State F (Lex P)} {i j k g r e p t d : Nat} {m : k ∈ b.w.keys}
  {δ : Lex P} [LE P] {sc : Scalars P} {q : Tiles} {G : ParityBR.Graph Nat}
  {pool : Nat → Roster} {xs : Legs}

def settle (s : Log F P) (b : RebuildLive.State F (Lex P)) (δ : Lex P) :=
  (s.tick δ).recolor (BoardHeight.h b)

def openNow (old : Log F P) (b : RebuildLive.State F (Lex P)) (k : Nat)
    (m : k ∈ b.w.keys) (q : Tiles) (pool : Nat → Roster) (r p : Nat)
    (xs : Legs) :=
  let z := old.expand b k m (fun i => old.offset + q.key i) (fun i => old.offset + q.key (2*i))
  let z' := z.rebind {z.desk with s := {z.desk.s with
    prev := fun l => (old.desk.s.prev l).map (Book.reroute (bud b.w k) p)
    depth := fun l => old.desk.s.depth l * (xs.length+1)}}
  cascade q pool z' r xs

omit [LE P] in
theorem present :
    (s.settle b δ).openNow b k m q pool r p xs =
      (s.before b δ).openArm b k m δ q pool r p xs := by
  unfold settle
  rw [←tickBack]
  rfl

variable [DecidableEq P] [DecidableEq F]

def settledResponse (s : Log F P) (b : RebuildLive.State F (Lex P)) (k : Nat)
    (m : k ∈ b.w.keys) (δ : Lex P) (q : Tiles) (pool : Nat → Roster)
    (g r t d : Nat) :=
  let p := (orient b k r g (q.mate q.t) m).2
  let xs := itinerary q b k g r m
  let z := (s.settle b δ).openNow b k m q pool r p xs
  (mustFold z.desk p r,z.finishArm r p xs t d,s.remaining b k m q xs)

theorem settled :
    let v := s.before b δ
    s.settledResponse b k m δ q pool g r t d =
      (mustFold (v.reopen b k m δ q pool g r).desk (orient b k r g (q.mate q.t) m).2 r,
       v.restore b k m δ q pool g r t d,s.remaining b k m q (itinerary q b k g r m)) := by
  unfold settledResponse
  simp only [present]
  rfl

#print axioms present
#print axioms settled
end BoardCalendar.Log
