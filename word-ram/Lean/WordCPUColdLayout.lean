import WordGaugeDirectClock
import WordBootComputedArm
import WordBootArrangedSmall

namespace WordAudit.Clock.Agenda.Send
open WordRAM WordRAM.Native WordRAM.FieldCPU
open RollKernel (Recipe)
open WordBootWiredImage (clockStart meeting)
open Repair.Reseat (recovery)
open Repair.Reseat.Campus (lead badge)
set_option maxHeartbeats 800000
set_option maxRecDepth 10000

def coldPrelude {k:Nat} (a:Recipe .rect (2*k) (4*k+1)) (ex:Joined.Exits)
    (resume halt:Nat) (init middle:List Code) :=
  lead a ex resume halt (init++badge a.tab (clockStart a ex resume halt init)++middle)

def coldTail {k:Nat} (a:Recipe .rect (2*k) (4*k+1)) (d:Nat) (ex:Joined.Exits)
    (resume halt alt q dest rise seedPc:Nat) (init middle through back:List Code) :=
  let l:=coldPrelude a ex resume halt init middle
  l++(assembledClock a d ex resume halt alt q dest rise seedPc init middle through back).drop
    (clockStart a ex resume halt l).length

theorem coldLayout {k:Nat} (a:Recipe .rect (2*k) (4*k+1)) (d:Nat) (ex:Joined.Exits)
    (resume halt alt q dest rise seedPc:Nat) (init middle through back:List Code) :
    assembledClock a d ex resume halt alt q dest rise seedPc init middle through back =
    WordBootComputed.program a ex resume halt (coldTail a d ex resume halt alt q dest rise seedPc init middle through back) := by
  let l:=coldPrelude a ex resume halt init middle
  let p:=(campusFront a ex resume halt alt init middle through).length
  let e:=meeting a ex resume halt l
  let tail:=goTail a d q dest
  let ext:=recovery e alt++(through++block a p rise seedPc)
  exact WordBootWiredImage.cold_layout a ex resume halt e (e+12) tail l ext back

#print axioms coldLayout
end WordAudit.Clock.Agenda.Send

namespace WordBootComputed
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary ParityCode
open WordRAM.FieldCPU.Joined (Exits)
open WordRelative.Source (Full two)
open WordBootFullWarm (pc0)
open WordBootSealLink (tail)
open WordBootWarmBudget (tailBasis)
open WordBootBasis (attach)
open RollKernel (Recipe)
set_option maxRecDepth 9800
set_option maxHeartbeats 1200000

theorem smallSource {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) (o : Exits)
    (resume stop : Nat) (back : List Code) :
    program a o resume stop back =
    WordBootWithPrices.program a.tab attach (pc0 a.tab)
      (tailBasis a.tab (tail a.tab
        (WordBootRosterAt.slot::(WordBootPrimeAt.text a.tab (first a.tab)++remains a o resume stop back)))) := by
  exact install a o resume stop back

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {b f : Nat} {sc : Scalars P} {C : Codec F f}

theorem small {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) (o : Exits)
    (resume stop : Nat) (back : List Code) (w : Nat→Int)
    (tiny : Small b (max 12 (WordBootStart.width u)))
    (run2 : u.m=2 → ∃ (W : Nat), u.Legal ∧ (∀ i<u.g,(w i).natAbs≤W) ∧
      WordBootWeightSpec.weightsOK u sc w ∧ Small b (WordBootBasisBudget.oldBound u) ∧
      Small b 479 ∧ Small b (2*(2*(u.g*W)+W+1))) :
    let I := rom b C u w
    let prog := program a o resume stop back
    (u.m=0 → Run C I prog (cold C I) (.finish (some [])) 5) ∧
    (u.m%2=1 → Run C I prog (cold C I) (.finish none) (6*(u.m/2)+6)) ∧
    (u.m=2 → ∃ ans q, Run C I prog (cold C I) (.finish ans) q ∧ reveal ans=two sc u ∧
      q≤WordBootLoading.prior u+3) := by
  simp only [smallSource]
  refine ⟨?_,?_,?_⟩
  · intro z
    exact WordBootEntry.empty (C:=C) sc attach _ _ w tiny z
  · intro z
    exact WordBootEntry.odd (C:=C) sc attach _ _ w tiny z
  · intro z
    obtain ⟨W,legal,bounded,correct,space,room,price⟩:=run2 z
    obtain ⟨ans,q,go,ret,bound⟩:=WordBootEntry.rankTwo (C:=C) attach _ _ legal z
      bounded correct space room price
    exact ⟨ans,q,go,ret,by unfold WordBootLoading.prior; omega⟩

#print axioms small
end WordBootComputed

namespace WordBootComputedArm
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary ParityCode
open WordRAM.FieldCPU.Joined (Exits)
open WordRelative.Source (Full two)
open RollKernel (Recipe)
set_option maxRecDepth 9800
set_option maxHeartbeats 1200000

theorem small {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) (o : Exits)
    (resume stop : Nat) (back : List Code) (d m g : Nat)
    {F : Type} [Lean.Grind.Field F] [DecidableEq F] [Fintype F]
    (A : Nat→Nat→F) (w : Nat→Int)
    (full : Full (integerInput m g A w))
    (bound : ∀ i<g,(w i).natAbs≤(2*g+2)^d) :
    let u := integerInput m g A w
    let C := finiteCodec F
    let I := rom (bits a o resume stop back d u.n) C u w
    let prog := WordBootComputed.program a o resume stop back
    (m=0 → Run C I prog (cold C I) (.finish (some [])) 5) ∧
    (m%2=1 → Run C I prog (cold C I) (.finish none) (6*(m/2)+6)) ∧
    (m=2 → ∃ ans q, Run C I prog (cold C I) (.finish ans) q ∧ reveal ans=two rational u ∧
      q≤WordBootLoading.prior u+3) := by
  let u := integerInput m g A w
  let W := (2*g+2)^d
  let t := WordBootSealLink.tail a.tab (WordBootRosterAt.slot::WordBootComputedBudget.back0 a o resume stop back)
  let X := WordBootWarmBudget.coeff a.tab t+WordBootComputedBudget.extra a resume stop
  let E := max 3 (d+1)
  let V := (u.n+2)^E
  let old := WordBootComputedBudget.bits a o resume stop back d u.n
  let b := bits a o resume stop back d u.n
  have en : old≤b := by unfold b bits WordGlobalWidth.bits; omega
  have grow {x : Nat} (room : Small old x) : Small b x := WordGlobalWidth.small_up room en
  have dim : u.m≤u.n := by
    rcases full with h|h
    · change u.m=0 at h
      rw [h];exact Nat.zero_le _
    exact h.2.1
  have V1 : 1≤V := Nat.one_le_pow _ _ (by omega)
  have leV : u.n+2≤V := by
    simpa only [Nat.pow_one] using
      (Nat.pow_le_pow_right (show 0<u.n+2 by omega) (show 1≤E by unfold E;omega))
  have big : 4000000≤X := by unfold X WordBootComputedBudget.extra;omega
  have S : max 12 (WordBootStart.width u)≤1300*V := by
    unfold WordBootStart.width Address.initial
    rw [show Address.static WordBootLoader.source=1229 from rfl]
    omega
  have pc : Small old (max 12 (WordBootStart.width u)) :=
    logWords_room _ _ _ _ (S.trans (Nat.mul_le_mul_right _ (by omega : 1300≤X)))
  apply WordBootComputed.small (C:=finiteCodec F) (u:=u) (sc:=rational) a o resume stop back w (grow pc)
  intro rank
  have legal : u.Legal := WordRelative.Source.legal full (by omega)
  have even : u.m%2=0 := by omega
  obtain ⟨s,_,_,z,_⟩:=WordBootExtendedBudget.all a.tab t legal even
    (WordBootComputedBudget.extra a resume stop) (show W≤(u.n+2)^d from Nat.le_refl _)
  have wide : Small old 479 :=
    logWords_room _ _ _ _ (Nat.le_trans (by omega : 479≤X) (Nat.le_mul_of_pos_right _ V1))
  exact ⟨W,legal,bound,integerWeights m g A w,grow s,grow wide,grow z⟩


theorem smallWide {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) (o : Exits)
    (resume stop : Nat) (back : List Code) (d m g extraBits : Nat)
    {F : Type} [Lean.Grind.Field F] [DecidableEq F] [Fintype F]
    (A : Nat→Nat→F) (w : Nat→Int)
    (full : Full (integerInput m g A w))
    (bound : ∀ i<g,(w i).natAbs≤(2*g+2)^d) :
    let u := integerInput m g A w
    let C := finiteCodec F
    let I := rom (bits a o resume stop back d u.n+extraBits) C u w
    let prog := WordBootComputed.program a o resume stop back
    (m=0 → Run C I prog (cold C I) (.finish (some [])) 5) ∧
    (m%2=1 → Run C I prog (cold C I) (.finish none) (6*(m/2)+6)) ∧
    (m=2 → ∃ ans q, Run C I prog (cold C I) (.finish ans) q ∧ reveal ans=two rational u ∧
      q≤WordBootLoading.prior u+3) := by
  let u := integerInput m g A w
  let W := (2*g+2)^d
  let t := WordBootSealLink.tail a.tab (WordBootRosterAt.slot::WordBootComputedBudget.back0 a o resume stop back)
  let X := WordBootWarmBudget.coeff a.tab t+WordBootComputedBudget.extra a resume stop
  let E := max 3 (d+1)
  let V := (u.n+2)^E
  let old := WordBootComputedBudget.bits a o resume stop back d u.n
  let b := bits a o resume stop back d u.n+extraBits
  have en : old≤b := by unfold b bits WordGlobalWidth.bits; omega
  have grow {x : Nat} (room : Small old x) : Small b x := WordGlobalWidth.small_up room en
  have dim : u.m≤u.n := by
    rcases full with h|h
    · change u.m=0 at h
      rw [h];exact Nat.zero_le _
    exact h.2.1
  have V1 : 1≤V := Nat.one_le_pow _ _ (by omega)
  have leV : u.n+2≤V := by
    simpa only [Nat.pow_one] using
      (Nat.pow_le_pow_right (show 0<u.n+2 by omega) (show 1≤E by unfold E;omega))
  have big : 4000000≤X := by unfold X WordBootComputedBudget.extra;omega
  have S : max 12 (WordBootStart.width u)≤1300*V := by
    unfold WordBootStart.width Address.initial
    rw [show Address.static WordBootLoader.source=1229 from rfl]
    omega
  have pc : Small old (max 12 (WordBootStart.width u)) :=
    logWords_room _ _ _ _ (S.trans (Nat.mul_le_mul_right _ (by omega : 1300≤X)))
  apply WordBootComputed.small (C:=finiteCodec F) (u:=u) (sc:=rational) a o resume stop back w (grow pc)
  intro rank
  have legal : u.Legal := WordRelative.Source.legal full (by omega)
  have even : u.m%2=0 := by omega
  obtain ⟨s,_,_,z,_⟩:=WordBootExtendedBudget.all a.tab t legal even
    (WordBootComputedBudget.extra a resume stop) (show W≤(u.n+2)^d from Nat.le_refl _)
  have wide : Small old 479 :=
    logWords_room _ _ _ _ (Nat.le_trans (by omega : 479≤X) (Nat.le_mul_of_pos_right _ V1))
  exact ⟨W,legal,bound,integerWeights m g A w,grow s,grow wide,grow z⟩


#print axioms smallWide

#print axioms small
end WordBootComputedArm
