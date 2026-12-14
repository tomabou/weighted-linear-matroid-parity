import BoardUntouched
import LocalShieldQueue
/-! Real mask, prices and sender status at the actual post-rebuild board.
Every surviving source has its original search height, including its
auxiliary perturbation. This uses column-by-column source exclusion. -/
namespace BoardReset
open Lean.Grind ParityCode ParityBud ParityBridge ParityCollision ParityPad ParityPrice
  ParityInvariant ForestLine.Executable BoardOrigin BoardScope RebuildGeometry
  RebuildLive RebuildMachine RebuildRep RebuildSupport BoardRead BoardQueue
  ParityGrowthSolve ParityDefect ParityGrowth ParityGrowthLift
  ParityPriceMotion ParityProgressWitness ParityShieldPort BoardUntouched
  LocalOne LocalShield

variable {F P Q : Type} {s b : RebuildLive.State F Q} {f : Nat → Nat}
  {cs ds : List Nat} {x i j k : Nat}

theorem depthPerm [IntModule Q] (S : Nat → Nat → Bool) (q : Nat → Q)
    (p : cs.Perm ds) (i : Nat) : depth S q cs i = depth S q ds i := by
  induction p with
  | nil => rfl
  | cons k _ ih => rw [depth,depth,ih]
  | swap => simp only [depth]; grind only
  | trans _ _ ih jh => exact ih.trans jh

theorem depthTransfer [IntModule Q] (tr : Transfer s b f) (m : i ∈ ends s.w.G) :
    depth b.w.S b.p.q b.cs i = depth s.w.S s.p.q s.cs i := by
  rw [←depthPerm b.w.S b.p.q tr.charged]
  have eq (ks : List Nat) (sub : ks ⊆ s.cs) :
      depth b.w.S b.p.q (ks.map f) i = depth s.w.S s.p.q ks i := by
    induction ks with
    | nil => rfl
    | cons j js ih =>
      have n : j ∈ s.cs := sub List.mem_cons_self
      rw [List.map_cons,depth,depth,tr.oldPrice _ n,
        ih (fun _ h => sub (List.mem_cons_of_mem _ h))]
      by_cases nz : s.p.q j ≠ 0
      · rw [tr.mask _ n (.inr nz) _ m]
      simp [show s.p.q j = 0 from Classical.byContradiction nz]
  exact eq _ (List.Subset.refl _)

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P}
  {a : Proposal F (Lex P)} {t : ParityInit.Table Nat F} {z : Result P}
  (h : ParityEncounter.Pending u sc t z) (d : ¬ParityRaw.common u z)

abbrev chart := (direct h d).chart
abbrev rename := (direct h d).rename
abbrev before := initial (BoardFirst.concrete h d)
abbrev amount (b : RebuildLive.State F (Lex P)) :=
  height b.w.S b.cs b.p.a b.p.q

theorem protection : Protected (chart h d) [] := by
  apply LocalShield.all
  intro J mem off
  exact False.elim (off mem)

theorem real : (chart h d).w.G = lines u := (direct h d).transfer.real

theorem cost (m : k ∈ cuts u t) : (chart h d).p.q (rename h d k) = z.time :=
  (direct h d).transfer.oldPrice _ m

theorem charged : ((cuts u t).map (rename h d)).Perm (chart h d).cs :=
  (direct h d).transfer.charged

theorem mask (m : k ∈ cuts u t) (r : i ∈ ends (lines u)) :
    (chart h d).w.S (rename h d k) i = true ↔ i/2 = k := by
  have nz : (before h d).p.q k ≠ 0 :=
    fun eq => (h.2.2.2.pos.2 (by rw [show z.time = 0 from eq]; grind only))
  have q : (chart h d).w.S (rename h d k) i = ParityGrowthWide.S u k i :=
    (direct h d).transfer.mask k m (.inr nz) i r
  rw [q,ParityGrowthWide.original u _ r,ParityPriceMotion.S,decide_eq_true_eq]

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] [DecidableEq P]
  [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P] in
theorem member (m : x/2 ∈ ids u) : pair (x/2) ∈ lines u := by
  rw [ParityGrowth.padded]
  exact List.mem_map_of_mem m

theorem renewed (m : x/2 ∈ ids u) (src : source (firstBoard u t z).B' (x/2) = true) :
    source t.B (x/2) = true ∧ x ∉ ParityRaw.route u z ∧
    (x ∈ (firstBoard u t z).B' ↔ x ∈ t.B) ∧ amount (chart h d) x = z.h x := by
  have r := (live_iff u _).mpr m
  obtain ⟨old,l,r'⟩ := prior h d (member m) src
  have off : x ∉ ParityRaw.route u z := by
    rcases (show x = (pair (x/2)).1 ∨ x = (pair (x/2)).2 by unfold pair; simp; omega) with a|a
    · exact fun i => l (a ▸ i)
    exact fun i => r' (a ▸ i)
  have eq := toggle h _ r
  simp only [off,decide_false,Bool.xor_false] at eq
  have own : x ∈ (firstBoard u t z).B' ↔ x ∈ t.B := by
    exact ⟨fun z => of_decide_eq_true (eq.symm.trans (decide_eq_true z)),
      fun z => of_decide_eq_true (eq.trans (decide_eq_true z))⟩
  refine ⟨old,off,own,?_⟩
  have pr := priceEq (BoardFirst.concrete h d) _ r
  change ParityPivotDual.col (firstBoard u t z).B' (before h d).p.a x =
    ParityPivotDual.col t.B (matrixPrice u t z) x at pr
  have keeps : (before h d).p.a x = matrixPrice u t z x := by
    unfold ParityPivotDual.col at pr
    by_cases a : x ∈ t.B <;> simp only [own,a,↓reduceIte] at pr <;> grind only
  have p : (chart h d).p.a x = (before h d).p.a x := (direct h d).transfer.prices x r
  have q : depth (chart h d).w.S (chart h d).p.q (chart h d).cs x =
      depth (ParityGrowthWide.S u) (fun _ => z.time) (cuts u t) x :=
    depthTransfer (direct h d).transfer r
  rw [amount,height,p,keeps,q,matrixPrice]
  grind only

#print axioms depthPerm
#print axioms depthTransfer
#print axioms protection
#print axioms real
#print axioms cost
#print axioms charged
#print axioms mask
#print axioms member
#print axioms renewed

end BoardReset
