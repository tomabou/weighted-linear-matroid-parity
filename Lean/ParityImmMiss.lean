import ParityImmAtlas
import ParitySenderScan

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace ImmMiss
open ImmAtlas

open ParityCode ParityGuard ParityBR ParityGrowth ParityCollision ParityBud
  ParityUnits ParitySenderPair ParitySenderTrack ParitySenderCuts ParitySenderReal

variable {F P Q : Type} {u : Input F P} {B : List Nat} {h : Nat → Q}
  {G H : Graph Nat} {s : State} {r g a t d i x : Nat} {f : Frame Nat Nat Q}
  {U : Units f Nat} {c : Chart u B h G}

variable (b : Patch c s H r g a t d U)
include b
theorem noStrong (ed : G.edge r a) (i j : Nat) (hj : Strong f i j) : ¬H.edge i j := by
  intro e
  obtain ⟨ne,si,sj⟩ := hj
  have pi : (frame u B h s).role i = .plus := (b.role i).mp si
  have pj : (frame u B h s).role j = .plus := (b.role j).mp sj
  obtain ⟨it,id⟩ := old b (live b si)
  obtain ⟨jt,jd⟩ := old b (live b sj)
  have o := b.edit.real _ _ it id jt jd e
  obtain ⟨hk,_,_,_,sr,lt⟩ := b.law.ok _ _ b.child
  have sa : (frame u B h s).role a = .plus := by
    rw [ParityGrowth.plus,←b.group]
    have z := b.paths.out.nd
    have n : a ≠ g := by simp at z; grind
    exact ⟨hk,.inr ⟨by rw [b.child]; simp,by rw [b.gate]; exact n⟩⟩
  rw [Outside,(cast b si).1,(cast b sj).1] at ne
  have other : r/2 ≠ a/2 := by rw [←b.group]; intro h; rw [h] at lt; omega
  rcases ParitySenderTrack.collision (ParityGrowth.atlas c b.law) pi pj sr sa ne other o ed with
    ⟨_,eq⟩|⟨eq,_⟩
  · subst j
    exact it ((b.edit.mate i).mp (b.edit.rev _ _ e))
  · subst i
    exact jt ((b.edit.mate j).mp e)

theorem missed {E : Type} [Lean.Grind.Field E] [DecidableEq E] [Lean.Grind.IntModule Q]
    [LE Q] [LT Q] [DecidableEq Q] {M : Nat → Nat → E} {X Y : List Nat}
    (ed : G.edge r a) (dual : ParityTight.Dual H (ParityNonzero.edge M X Y) Nat Q)
    (apart : ∀ i ∈ X, i ∉ Y) :
    ParitySenderScan.find (atlas b) dual (ends (lines u)) = none :=
  (ParitySenderScan.missed (atlas b) dual apart (fun _ sx => live b sx)).mpr (noStrong b ed)

#print axioms noStrong
#print axioms missed
end ImmMiss
