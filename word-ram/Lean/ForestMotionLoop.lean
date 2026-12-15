import ForestMarket

/-!
An arbitrary closed state advances, with the executable clock reading
the *current* heights. The successor is again a valid market for the
next round. An actual Shift, not only feasibility of the resulting
matrix, is derived.
-/
namespace ForestLine.Post
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ParityPriceMotion ParityBud ParityGuard ParityClipRay ParityShieldPort
  ParityProgressWitness ParityProgressSlope ParityProgressNext ParityInvariantPrice
  ParityProgressEdit ParityProgressRun ForestLine.Executable
variable {F P : Type} {u : Input F P}
  [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  {w : Certificate u sc t z} {x y k : Nat} {q : Post w}
  {c : Choice} {s : Pulse P} {δ : Lex P}

theorem current (h : Readout c q) (s : Pulse P) :
    c.frameAt u t s.R s.L s.h = q.view s :=
  congrArg (fun f : Frame Nat (Option Nat) (Lex P) => { f with h := s.h })
    (h.frameAt s.R s.L)

noncomputable def increase (q : Post w) (s : Pulse P) (δ : Lex P) : Pulse P :=
  {s with a := along s.a (q.vertex (send s) s.L) δ
          p := along s.p q.turn δ
          h := along s.h (q.duty (send s) s.L) δ
          time := s.time + δ }

theorem pushed (h : Readout c q) :
    push u t c s δ = q.increase s δ := by
  rw [push,h.velocity,h.direction,h.duty]
  rfl

noncomputable def book (q : Post w) (s : Pulse P) (xs ys : List Nat) : Board Nat Nat F (Lex P) :=
  ⟨xs,ys,q.ds,q.cs,q.table,s.a,s.p⟩

structure Dial (q : Post w) (s : Pulse P) (δ : Lex P) : Prop where
  closed : ParityGuard.Closed (q.view s) q.table
  positive : 0 < δ
  first : First (q.view s) (limit []) q.table (δ+δ)
  opened : ¬ParityGuard.Closed (q.view (q.increase s δ)) q.table
  market : q.Market (q.increase s δ)
  shift : ∀ i xs ys, Shift (ParityCollision.lines u) t.B q.area q.pairAt i
      (q.book s xs ys) q.us q.zs (q.increase s δ).a (q.increase s δ).p δ
      ((q.view s).role i)

#print axioms current
#print axioms pushed

namespace Market
variable (m : q.Market s)
include m

theorem first (v : ParityPriceEvent.Valid u sc t) (ok : Prepared q)
    (cl : ParityGuard.Closed (q.view s) q.table)
    (even : u.m%2 = 0) (pos : 0 < ParityDefect.defect t.B (ParityCollision.lines u)) :
    ∃ δ, 0 < δ ∧ First (q.view s) (limit []) q.table (δ+δ) := by
  have eps : 0 < (scalars sc).unitW := by have := (scalars sc).positive; grind
  obtain ⟨K,rep⟩ := q.ordered v
  exact ParityProgressNext.first (m.ray v ok) v.part (q.axesNodup v) v.basis pos
    (ParityPad.disjoint u) (ParityPad.padded u even) rep m.outside cl (q.allSupport v) _ eps
    (fun x => ⟨_,halves sc x⟩)

theorem progress (v : ParityPriceEvent.Valid u sc t) (ok : Prepared q)
    (cl : ParityGuard.Closed (q.view s) q.table) (p : 0 < δ)
    (e : First (q.view s) (limit []) q.table (δ+δ)) : q.Dial s δ := by
  obtain ⟨nn,df⟩ := legal (m.ray v ok) m.outside cl p e.2
  have sh (i : Nat) (xs ys : List Nat) :
      Shift (ParityCollision.lines u) t.B q.area q.pairAt i
        (q.book s xs ys) q.us q.zs (q.increase s δ).a (q.increase s δ).p δ
        ((q.view s).role i) :=
    ⟨rfl,p,m.motion ok δ,⟨nn,df⟩,ParityClipRay.speed (m.pattern.speed i) _ _ _⟩
  have event : Event (ParityCollision.lines u) t.B q.area q.pairAt 0
      (q.book s t.B t.N) (q.book (q.increase s δ) t.B t.N) (some ((q.view s).role 0)) :=
    .dual (sh 0 _ _)
  refine ⟨cl,p,e,update_opens e.1 (by simp [limit]),?_,sh⟩
  refine ⟨m.pattern,m.nodup,?_,?_,?_,?_,(m.motion ok δ).df3',nn,df,
    Ledger.edit (b:=q.book s t.B t.N) (c:=q.book (q.increase s δ) t.B t.N) m.ledger
      (.next event (.empty _))⟩
  · change 0 ≤ s.time + δ
    have := m.elapsed
    grind
  · change along s.p q.turn δ = q.nextRate (s.time + δ)
    rw [m.rates,nextRate,nextRate]
    funext k
    simp only [along]
    cases q.turn k <;> simp only [move] <;> grind
  · intro i h
    change along s.a (q.vertex (send s) s.L) δ i = _
    rw [along,vertex,ite_eq_left h,move,m.fixed _ h]
  intro i
  exact (ParityClipRay.speed (m.pattern.speed i) s.a s.p δ).trans
    (congrArg (fun p => move (q.duty (send s) s.L i) p δ) (m.height i))

theorem scan (v : ParityPriceEvent.Valid u sc t) (h : Readout c q)
    (cl : ParityGuard.Closed (q.view s) q.table)
    (even : u.m%2 = 0) (pos : 0 < ParityDefect.defect t.B (ParityCollision.lines u)) :
    ∃ δ, moveNext u sc t z c s = some (q.increase s δ) ∧ q.Dial s δ := by
  obtain ⟨δ,p,e⟩ := m.first v h.chosen.ready cl even pos
  have calcDelta : c.delta u sc t z s.R s.L s.h = some δ := by
    rw [Choice.delta,current h,h.table,h.rows,h.cols]
    exact Clock.scanned _ _ _ _ _ (q.allSupport v) e
  exact ⟨δ,by rw [moveNext,calcDelta,Option.map_some,pushed h],m.progress v h.chosen.ready cl p e⟩
#print axioms first
#print axioms progress
#print axioms scan

end Market
end ForestLine.Post
