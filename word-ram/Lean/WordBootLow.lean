import WordBootWithPrices
import WordLowSeedAttach
import WordWidthGrand

/-! No advice at the first numerical/price boundary: the native selector
builds sparse low prices on the raw matrix, computes block dimensions,
and then the fixed stencil constructs the numerical starting view. -/
namespace WordBootLow
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary ParityCode
open WordRAM.FieldCPU (state)
open WordRAM.FieldCPU.Gauss (suffix ceiling Result charge)
open WordRelative.Source (Good boot seed)
open WordBootWithPrices (frontWith)
open WordBootAuxCPU (atPC)
open WordBootStart (lower_reg)
open WordBootPanel (Main)
open RollCode (Tape pack)
open TensorBlocks (Table)
open PortController (grand span)
open ParityPriceDigits (count)
open WordRAM.Native.Low32 (InputAt)
open WordRAM.Native.Low32.Seed.Gate.Serial (bounds)
open WordRAM.Native.Low32.Seed.Gate.Serial.Attach (stage)

set_option maxRecDepth 7000
set_option maxHeartbeats 1600000

def init (p : Nat) := stage p ++ WordWidthGrand.code (p+61) (p+77)
theorem length (p : Nat) : (init p).length=77 := rfl
def cost (u : Input F P) := bounds u+52+(42*WordAudit.blockWidth (grand u)+20)

variable {b f : Nat} {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P]
  [DecidableLE P] [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P]
  [OrderedAdd P] {u : Input F P} {sc : Scalars P} {T : Table} {C : Codec F f}

def Ready (ok : Good T sc u (boot T sc u)) (w : Nat→Int) (H : File b) :=
  Main u H w ∧ InputAt sc (grand u) (seed ok).x H.main (fun i=>i+1) (span u+1) 0 ∧
    WordWidthCount.Ready H (grand u) (WordAudit.blockCount (grand u))

theorem prepare {B : Nat} {z : Ctrl F P} {H : File b}
    (ret : Nat) (tail : List Code) (legal : u.Legal) (even : u.m%2=0) (large : 4≤u.m)
    (ok : Good T sc u (boot T sc u)) {w : Nat→Int} {W : Nat}
    (sz : Small b B) (addr : Address.Bounded z B) (hx : WordBootWinner.WinnerAt sc u z)
    (small : Small b 556) (field : Small b ((u.m+1)*span u+2))
    (word : Main u H w) (bounded : ∀ i<u.g,(w i).natAbs≤W)
    (correct : WordBootWeightSpec.weightsOK u sc w)
    (price : Small b (2*(2*(u.g*W)+W+1))) (wide : Small b (5*grand u)) :
    ∃ (x : Ctrl F P) (Q : File b) (q : Nat), Run C (rom b C u w) (WordBootWithPrices.program T init ret tail)
        (atPC (lower b C z) H 480)
        (.step (atPC (lower b C x) Q (frontWith init).length)) q ∧
      q≤cost u ∧ WordBootWinner.WinnerAt sc u x ∧ Address.Bounded x B ∧ Ready ok w Q := by
  let I := rom b C u w
  let p : Nat := 480
  let A := WordBootLinked.front
  let D := suffix T (frontWith init).length ret tail
  let E := A++stage A.length
  have ap : A.length=p := WordBootLinked.length
  have ep : E.length=p+61 := by rw [List.length_append,WordRAM.Native.Low32.Seed.Gate.Serial.Attach.length,ap]
  have fp : (frontWith init).length=p+77 := by
    rw [frontWith,List.length_append,length,WordBootLinked.length]
  have eq : WordBootWithPrices.program T init ret tail=A++stage A.length++WordWidthGrand.code (p+61) (p+77)++D := by
    unfold WordBootWithPrices.program
    rw [←WordRAM.FieldCPU.Gauss.tail]
    simp only [frontWith,init,ap,A,D,List.append_assoc]
  obtain ⟨x,R,a,t0,f0,hx',addr',pr,low⟩ :=
    WordRAM.Native.Low32.Seed.Gate.Serial.Attach.run (C:=C) (I:=I) (file:=H) (r:=span u+1) A
      (WordWidthGrand.code (p+61) (p+77)++D)
      (by rw [ap]; exact small.down (by decide : 540≤556))
      (small.down (by decide : 66≤556)) field hx sz addr large even legal ok word correct bounded price (by omega)
  have mAt : labelAt (lower b C x) (.reg 0)=u.m :=
    lower_reg hx'.height small_zero (sz.down (hx'.height ▸ addr'.2 0))
  have jAt : labelAt (lower b C x) (.reg 4)=count u :=
    lower_reg hx'.count (small.down (by decide : 4≤556)) (sz.down (hx'.count ▸ addr'.2 4))
  have twice : u.m+count u=grand u := by unfold grand; omega
  obtain ⟨S,feeWidth,t1,f1,base,sM,sA⟩ := WordWidthGrand.run (C:=C) (I:=I) (σ:=lower b C x) (H:=R)
    E D (p+77) (by rw [ep]; exact small) mAt jAt (by have := legal.1; omega)
    (by rwa [twice])
  rw [ap] at t0
  have t0' : Run C I (WordBootWithPrices.program T init ret tail)
      (atPC (lower b C z) H 480) (.step (atPC (lower b C x) R (p+61))) a := by
    rw [eq,ap]
    simpa only [List.append_assoc] using t0
  have t1' : Run C I (WordBootWithPrices.program T init ret tail)
      (atPC (lower b C x) R (p+61)) (.step (atPC (lower b C x) S (frontWith init).length)) feeWidth := by
    rw [ep] at t1
    rw [eq,fp]
    simpa only [E,List.append_assoc] using t1
  have sMain : Main u S w := ⟨fun j hj => by rw [sM]; exact pr.correct j hj,
    base.neg,base.one⟩
  have sLow : InputAt sc (grand u) (seed ok).x S.main (fun i=>i+1) (span u+1) 0 := by
    rw [sM]
    exact low
  have db : WordWidthCount.Ready S (grand u) (WordAudit.blockCount (grand u)) := twice ▸ base
  rw [twice] at f1
  exact ⟨x,S,a+feeWidth,t0'.append t1',by unfold cost; omega,hx',addr',sMain,sLow,db⟩

theorem linked (ret : Nat) (tail : List Code) (legal : u.Legal) (even : u.m%2=0) (large : 4≤u.m)
    (ok : Good T sc u (boot T sc u)) {w : Nat→Int} {W : Nat}
    (bounded : ∀ i<u.g,(w i).natAbs≤W) (correct : WordBootWeightSpec.weightsOK u sc w)
    (space : Small b (WordBootWinner.budget u+59*u.m*u.n))
    (room : Small b 556) (field : Small b ((u.m+1)*span u+2))
    (price : Small b (2*(2*(u.g*W)+W+1))) (wide : Small b (5*grand u))
    (cap : Small b (ceiling T (frontWith init) tail ret
      (max (WordBootWinner.budget u+59*u.m*u.n) u.n)+charge u)) :
    ∃ (x : Ctrl F P) (H : File b) (Y : Tape F) (q : Nat),
      Run C (rom b C u w) (WordBootWithPrices.program T init ret tail) (cold C (rom b C u w))
        (.step (state C H (pack x Y ret))) q ∧
      q≤1743*u.m*u.n+32*u.g+16*(u.m/2)+38+cost u+charge u ∧ Ready ok w H ∧
      Result T u x b (ceiling T (frontWith init) tail ret
        (max (WordBootWinner.budget u+59*u.m*u.n) u.n)+charge u) (seed ok).x.line Y := by
  apply WordBootWithPrices.linked (stage:=init) ret tail legal even large ok bounded correct space
    (room.down (by decide : 479≤556)) price cap (Ready ok w)
  intro z H hz weights ad
  exact prepare ret tail legal even large ok space ad hz room field weights bounded correct price wide

#print axioms linked
end WordBootLow
