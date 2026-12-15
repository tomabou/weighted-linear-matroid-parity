import ParitySenderReal
import ParityConnectLast

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Odd traces of all touched positive cuts, from single-piece traces.
In particular the global odd-trace field of a Scan is unnecessary. -/
namespace ParitySenderCuts
open Lean.Grind ParitySenderTrack ParitySenderPair ParityUnits ParityGuard ParityBR
  ParityBud ParityOptimal
variable {V K L P : Type} {g : Frame V K P} {u : Units g L} {G : Graph V}
  {v w x y : V} {as T B : List V} {A : Atlas u G} {s : V → Bool}

def Odd (s : V → Bool) (J : List V) := pop s J ≠ 0 → pop s J % 2 = 1

theorem combine (l : Odd s T) (r : Odd s B)
    (off : ∀ i ∈ T, ∀ j ∈ B, s i = true → s j ≠ true) : Odd s (T++B) := by
  unfold Odd
  rw [pop_append]
  by_cases h : pop s T = 0
  · rwa [h,Nat.zero_add]
  · have e : pop s B = 0 := by
      apply (ParityTight.zero _).mpr
      intro j hj sj
      apply h
      exact (ParityTight.zero _).mpr (fun i hi si => off i hi j hj si sj)
    rw [e,Nat.add_zero]
    exact l

structure Marks (A : Atlas u G) : Prop where
  left : ∀ s, G.pos (fun i => s i = true) → ∀ v, g.role v = .plus → Odd s (A.J v)
  right : ∀ s, G.pos (fun i => s i = true) → ∀ w v, g.role w = .plus →
    u.prev (g.block w) = some v → Odd s (A.I w)

theorem oddArm (h : Way u v as x) (d : Local A) (m : Marks A)
    (pos : G.pos (fun i => s i = true)) : Odd s (arm A v as) := by
  induction h with
  | @last x sx =>
    simp only [arm,tail,List.flatMap_nil,List.append_nil]
    exact m.left _ pos _ sx
  | @next v w ws x sw e t ih =>
    have sv := (u.parent _ _ sw e).1
    apply combine (m.left _ pos _ sv)
    · rw [tail_step]
      apply combine (m.right s pos w v sw e) ih
      intro i hi j hj si sj
      have a := (A.input _ _ sw e).2.2 _ hi
      rcases List.mem_append.mp hj with out|after
      · have same := (d.ins _ _ sw e).1.child.localCut _ pos i hi si j
          (List.mem_append.mpr (.inr out)) sj
        exact ((A.input _ _ sw e).2.2 _ same).2.1 out
      · have lt := deeper A t after
        rw [←d.confined _ pos i j si sj,a.1] at lt
        omega
    · intro i hi j hj si sj
      have lt := deeper A (.next sw e t) hj
      rw [←d.confined _ pos i j si sj,((A.output v sv).2 i hi).1] at lt
      omega

theorem oddPath (sx : g.role x = .plus) (sy : g.role y = .plus)
    (diff : root u x ≠ root u y) (d : Local A) (m : Marks A)
    (pos : G.pos (fun i => s i = true)) : Odd s (path A x y) := by
  obtain ⟨ol,l⟩ := generated u sx
  obtain ⟨pr,r⟩ := generated u sy
  exact combine (oddArm l d m pos) (oddArm r d m pos)
    (fun i hi j hj si sj => disjoint l r (.stop ol) (.stop pr) diff (A:=A)
      hi hj (d.confined _ pos i j si sj))

open ParityConnectGate ParityConnectSlots ParityConnectLabels ParityConnect
  ParityPeelPass ParityPeelMixed
variable {F Q C : Type} [Field F] [IntModule Q] [LE Q] [LT Q]
  {N B' N' D E U W H R Z : List V} {M : V → V → F} {p : C → Gate V}
  {d : ParityTight.Dual G (ParityNonzero.edge M (B++(D++U)) (N++(E++W))) C Q}
  {old new : List C}

/-- Retained slots are untouched. Replacement slots are provided
only for touched positive cuts. All names are in the old coordinates.
No parity, orientation or matching hypothesis is placed on the path. -/
structure Slots (d : ParityTight.Dual G (ParityNonzero.edge M (B++(D++U)) (N++(E++W))) C Q)
    (B' N' H R Z : List V) (p : C → Gate V) (old new : List C) : Prop where
  labels : Layout B N B' N' D E U W ((new.map p).map Gate.col) ((new.map p).map Gate.row) H R Z
  rows : (old.map p).map Gate.row = D
  cols : (old.map p).map Gate.col = E
  lam : Laminar d.S d.cs
  ports : ∀ k ∈ old++new, Ports d.S d.cs p k
  oldOrder : old.Pairwise (fun i j => ¬Below d.S j i)
  newOrder : new.Pairwise (fun i j => ¬Below d.S j i)
  missed : ∀ k ∈ old, pop (d.S k) ((R++U)++(Z++W)) = 0
  select : ∀ k, k ∈ new ↔ k ∈ d.cs ∧ 0 < d.q k ∧ pop (d.S k) ((R++U)++(Z++W)) ≠ 0
  bt2 : ∀ k ∈ old, Secure M (p k)
  df3 : ∀ k ∈ old, sep d.S d.q d.cs (p k).row (p k).col = d.h (p k).row + d.h (p k).col

theorem board (sx : g.role x = .plus) (sy : g.role y = .plus)
    (diff : root u x ≠ root u y) (loc : Local A) (m : Marks A)
    (z : Slots d B' N' H R Z p old new) (split : (path A x y).Perm ((R++U)++(Z++W))) :
    Board d B' N' H R Z p old new := by
  refine ⟨z.labels,z.rows,z.cols,⟨z.lam,z.ports,z.oldOrder,z.newOrder,z.missed,z.select,?_⟩,
    z.bt2,z.df3⟩
  intro k hk pos
  rw [←pop_perm _ split]
  exact oddPath sx sy diff loc m ((d.pos _).mpr ⟨k,hk,pos,rfl⟩)

#print axioms combine
#print axioms oddArm
#print axioms oddPath
#print axioms board
end ParitySenderCuts
