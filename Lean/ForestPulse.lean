import ForestDialRead

/-!
Fully computed post-merge price motion: select actual arms from the
forest, rescan the masked matrix, choose the least positive event,
and move both coordinates of all signed prices and cut prices.
-/
namespace ForestLine.Executable
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ParityBud ParityGuard ParityClipRay ParityLayout ParityPriceMotion
  ParityProgressWitness
variable {F P : Type} {u : Input F P}

structure Pulse (P : Type) where
  R : List Nat
  L : List Nat
  a : Nat → Lex P
  p : Nat → Lex P
  h : Nat → Lex P
  time : Lex P

variable [IntModule P] [LE P] [DecidableLE P] [Field F] [DecidableEq F] [DecidableEq P]

def start (u : Input F P) (t : ParityInit.Table Nat F) (z : Result P) (c : Choice) : Pulse P :=
  let b := c.result u t z
  ⟨b.1,b.2,c.signed u t z,Post.rates u z,c.reduced u z,0⟩

def push (u : Input F P) (t : ParityInit.Table Nat F) (c : Choice)
    (s : Pulse P) (δ : Lex P) : Pulse P :=
  { s with a := along s.a (c.velocity u t s.R s.L) δ
           p := along s.p (c.direction u t) δ
           h := along s.h (c.duty u s.R s.L) δ
           time := s.time + δ }

def moveNext (u : Input F P) (sc : Scalars P) (t : ParityInit.Table Nat F)
    (z : Result P) (c : Choice) (s : Pulse P) : Option (Pulse P) :=
  (c.delta u sc t z s.R s.L s.h).map (push u t c s)

def step (u : Input F P) (sc : Scalars P) (t : ParityInit.Table Nat F)
    (z : Result P) : Option (Pulse P) :=
  let c := select u z
  moveNext u sc t z c (start u t z c)

variable [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  {w : Certificate u sc t z} {q : Post w} {c : Choice}
  {δ : Lex P} {R L : List Nat}

theorem scanned (v : ParityPriceEvent.Valid u sc t) (h : Readout c q)
    (f : q.Fired (fun x => x ∈ R) L δ) :
    c.delta u sc t z R L q.reduced = some δ := by
  rw [Choice.delta,h.frameAt,h.table,h.rows,h.cols]
  exact Clock.scanned _ _ _ _ _ (q.allSupport v) f.first

structure Accurate (q : Post w) (s : Pulse P) : Prop where
  output : (s.R,s.L) = q.result
  fired : q.Fired (fun x => x ∈ s.R) s.L s.time
  cost : s.p = q.nextRate s.time
  price : s.a = q.nextSigned (fun x => x ∈ s.R) s.L s.time
  heights : ∀ i, height q.area q.cs s.a s.p i = s.h i
  advanced : s.h = (ParityGuard.advance (q.front (fun x => x ∈ s.R) s.L) s.time).h

theorem startEq (h : Readout c q) :
    start u t z c = ⟨q.result.1,q.result.2,q.signed,Post.rates u z,q.reduced,0⟩ := by
  rw [start,h.result,h.signed,h.reduced]

theorem moved (v : ParityPriceEvent.Valid u sc t) (h : Readout c q)
    (f : q.Fired (fun x => x ∈ q.result.1) q.result.2 δ) :
    ∃ s, moveNext u sc t z c (start u t z c) = some s ∧ Accurate q s := by
  rw [moveNext,startEq h]
  dsimp only
  rw [scanned v h f,Option.map_some]
  refine ⟨_,rfl,?_⟩
  rw [push]
  dsimp only
  rw [h.velocity,h.direction,h.duty,AddCommMonoid.add_comm,AddCommMonoid.add_zero]
  refine ⟨rfl,f,rfl,rfl,?_,rfl⟩
  intro i
  exact (ParityClipRay.speed (q.speed (q.finish v).1 i) q.signed (Post.rates u z) δ).trans
    (congrArg (fun p => move (q.duty (fun x => x ∈ q.result.1) q.result.2 i) p δ)
      (q.priceIdentities i i).2)

theorem actual (run : ParityEncounter.run u sc = .merge t z) :
    ∃ w : Certificate u sc t z, ∃ q : Post w, ∃ s,
      Readout (select u z) q ∧ q.Physical ∧ step u sc t z = some s ∧ Accurate q s := by
  have h := ParityEncounter.progress u sc
  rw [run] at h
  obtain ⟨w,q,c,p,δ,f⟩ := firstMove run
  obtain ⟨s,e,a⟩ := moved h.1.1 c f
  exact ⟨w,q,s,c,p,e,a⟩
#print axioms scanned
#print axioms startEq
#print axioms moved
#print axioms actual

end ForestLine.Executable
