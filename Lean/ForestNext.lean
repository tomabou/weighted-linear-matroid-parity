import ForestRay
import ForestAfterDual

/-!
A positive next event exists from the actual full post-merge closure.
No cap, candidate pair, lower bound on the next step, or feasible
future state is supplied. The event takes place on the matrix already
returned by the executable initial rescan.
-/
namespace ForestLine
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ParityPriceMotion ParityBud ParityGuard ParityClipRay ParityShieldPort
  ParityProgressWitness ParityProgressNext ParityProgressEdit ParityProgressRun
  ParityInvariantPrice
variable {F P : Type} {u : Input F P}
  [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  {w : Certificate u sc t z}

omit [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P] in
theorem mergeEven (e : ParityEncounter.run u sc = .merge t z) : u.m % 2 = 0 := by
  rw [ParityEncounter.run] at e
  split at e
  · contradiction
  omega

#print axioms mergeEven

namespace Post
variable (q : Post w) {R : Nat → Prop} {L : List Nat} {δ : Lex P}

structure Fired (R : Nat → Prop) (L : List Nat) (δ : Lex P) : Prop where
  positive : 0 < δ
  first : First (q.front R L) (limit []) q.table (δ+δ)
  nonnegative : ∀ k ∈ q.cs, 0 ≤ q.nextRate δ k
  feasible : ∀ i j, q.table i j ≠ 0 →
    sep q.area (q.nextRate δ) q.cs i j ≤ q.nextSigned R L δ i + q.nextSigned R L δ j
  opened : ¬ParityGuard.Closed (ParityGuard.advance (q.front R L) δ) q.table
  ledger : Ledger u sc (drop P) t.B t.N q.table (q.nextSigned R L δ)
  dual : Nonempty (ParityTight.Dual (q.after R L δ) (Touch q.table) Nat (Lex P))

theorem fire (v : ParityPriceEvent.Valid u sc t) (ok : Prepared q)
    (run : q.Reach R L) (stop : q.Strict R L)
    (even : u.m%2 = 0) (pos : 0 < ParityDefect.defect t.B (ParityCollision.lines u)) :
    ∃ δ, q.Fired R L δ := by
  let r := q.ray v ok run
  have fe := q.feasibleFrame (R:=R) (L:=L) v ok
  have cl := q.closedFrame stop
  have eps : 0 < (scalars sc).unitW := by have := (scalars sc).positive; grind
  obtain ⟨K,rep⟩ := q.ordered v
  obtain ⟨δ,p,e⟩ := ParityProgressNext.first r v.part (q.axesNodup v) v.basis pos
    (ParityPad.disjoint u) (ParityPad.padded u even) rep fe cl (q.allSupport v) _ eps
    (fun x => ⟨_,halves sc x⟩)
  obtain ⟨nn,df⟩ := legal r fe cl p e.2
  refine ⟨δ,p,e,nn,df,update_opens e.1 (by simp [limit]),?_,⟨q.afterDual p df⟩⟩
  let b : Board Nat Nat F (Lex P) := ⟨t.B,t.N,q.ds,q.cs,q.table,q.signed,rates u z⟩
  let c := { b with a := q.nextSigned R L δ, q := q.nextRate δ }
  have step : Shift (ParityCollision.lines u) t.B q.area q.pairAt 0 b q.us q.zs
      (q.nextSigned R L δ) (q.nextRate δ) δ (q.duty R L 0) := by
    refine ⟨rfl,p,q.motion ok run δ,⟨nn,df⟩,?_⟩
    exact ParityClipRay.speed (q.speed run _) _ _ _
  have event : Event (ParityCollision.lines u) t.B q.area q.pairAt 0 b c (some (q.duty R L 0)) :=
    .dual step
  exact Ledger.edit (b:=b) (c:=c) (q.edited v) (.next event (.empty _))

theorem second (v : ParityPriceEvent.Valid u sc t) (ok : Prepared q)
    (even : u.m%2 = 0) (pos : 0 < ParityDefect.defect t.B (ParityCollision.lines u)) :
    ∃ δ, q.Fired (fun x => x ∈ q.result.1) q.result.2 δ :=
  q.fire v ok (q.finish v).1 (q.atStop v ok) even pos
#print axioms fire
#print axioms second

end Post

theorem firstMove (run : ParityEncounter.run u sc = .merge t z) :
    ∃ w : Certificate u sc t z, ∃ q : Post w,
      Executable.Readout (Executable.select u z) q ∧ q.Physical ∧
      ∃ δ, q.Fired (fun x => x ∈ q.result.1) q.result.2 δ := by
  have h := ParityEncounter.progress u sc
  rw [run] at h
  obtain ⟨w,q,c,p⟩ := Executable.computes run
  exact ⟨w,q,c,p,q.second h.1.1 c.chosen.ready (mergeEven run) h.1.2.1⟩
#print axioms firstMove

end ForestLine
