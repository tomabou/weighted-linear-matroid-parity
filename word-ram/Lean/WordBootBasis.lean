import WordBootLow
import WordLowSeedRich
import WordBasisWrapper

/-! The sparse low seeds, runtime block dimensions, and the actual
canonical Gram basis use one pre-stencil Word-RAM program. The numerical
sweep preserves the physical price file from these stages. -/
namespace WordBootBasis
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
open WordRAM.Native.Low32 (InputAt Has)
open WordRAM.Native.Low32.Seed.Gate.Serial (Retained bounds)
open WordRAM.Native.Low32.Seed.Gate.Serial.Attach (stage)
open WordRAM.Native.Launch (Seeded)
open WordAudit (blockCount blockWidth)

set_option maxRecDepth 7000
set_option maxHeartbeats 2000000

def attach (p : Nat) := stage p ++ WordRAM.Native.Launch.start (p+61)
theorem length (p : Nat) : (attach p).length=87 := rfl
def cost (u : Input F P) := bounds u+52+1700*(grand u*grand u*blockWidth (grand u))

variable {b f : Nat} {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P]
  [LE P] [DecidableLE P] [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P]
  [OrderedAdd P] {u : Input F P} {sc : Scalars P} {T : Table} {C : Codec F f}

def Ready (ok : Good T sc u (boot T sc u)) (w : Nat→Int) (K : Nat) (H : File b) :=
  InputAt sc (grand u) (seed ok).x H.main (fun i=>i+1) (span u+1) 0 ∧
  Retained T sc u (seed ok).x H.main ∧
  ∃ A, Seeded u w A H (blockCount (grand u)) (blockWidth (grand u)) K

omit [DecidableLE P] [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem has_stays {A D : File b} {n i : Nat} {X : ParityPrice.Lex P}
    (h : Has sc A.main n i X) (e : D.main .gram=A.main .gram) :
    Has sc D.main n i X := by
  obtain ⟨a,h,s⟩ := h.present
  exact ⟨_,⟨h.addr,fun j hj=>by unfold WordRAM.get; rw [e]; exact h.read j hj,h.bound⟩,s⟩

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem low_stays {A D : File b} (ok : Good T sc u (boot T sc u))
    (h : InputAt sc (grand u) (seed ok).x A.main (fun i=>i+1) (span u+1) 0)
    (e : D.main .gram=A.main .gram) :
    InputAt sc (grand u) (seed ok).x D.main (fun i=>i+1) (span u+1) 0 :=
  ⟨fun i hi => ⟨(h.base i hi).1,has_stays (h.base i hi).2 e⟩,⟨h.zero.1,has_stays h.zero.2 e⟩⟩

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem seed_stays {A D : File b} (ok : Good T sc u (boot T sc u))
    (h : Retained T sc u (seed ok).x A.main) (e : D.main .gram=A.main .gram) :
    Retained T sc u (seed ok).x D.main := by
  obtain ⟨J,y,p,a,g,s,st,m⟩ := h
  have move (i j k : Nat) : WordRAM.get D.main .gram i j k=WordRAM.get A.main .gram i j k := by
    unfold WordRAM.get
    rw [e]
  exact ⟨J,y,p,a,g,s,st,⟨fun i h=>(move _ _ _).trans (m.coord i h),
    fun i h=>(move _ _ _).trans (m.buddy i h),fun i h=>(move _ _ _).trans (m.direct i h),
    fun i h=>(move _ _ _).trans (m.indirect i h),fun i h=>(move _ _ _).trans (m.swing i h),
    (move _ _ _).trans m.line,(move _ _ _).trans m.top,(move _ _ _).trans m.mate⟩⟩

theorem prepare {B K : Nat} {z : Ctrl F P} {H : File b}
    (ret : Nat) (tail : List Code) (legal : u.Legal) (even : u.m%2=0) (large : 4≤u.m)
    (ok : Good T sc u (boot T sc u)) {w : Nat→Int} {W : Nat}
    (sz : Small b B) (addr : Address.Bounded z B) (hx : WordBootWinner.WinnerAt sc u z)
    (small : Small b 566) (field : Small b ((u.m+1)*span u+2))
    (word : Main u H w) (bounded : ∀ i<u.g,(w i).natAbs≤W)
    (correct : WordBootWeightSpec.weightsOK u sc w)
    (price : Small b (2*(2*(u.g*W)+W+1))) (basis : Small b (6*grand u))
    (space : Small b K) (cap : 2*(u.g*W)+2≤K) :
    ∃ (x : Ctrl F P) (Q : File b) (q : Nat), Run C (rom b C u w) (WordBootWithPrices.program T attach ret tail)
        (atPC (lower b C z) H 480)
        (.step (atPC (lower b C x) Q (frontWith attach).length)) q ∧
      q≤cost u ∧ WordBootWinner.WinnerAt sc u x ∧ Address.Bounded x B ∧ Ready ok w K Q := by
  let I := rom b C u w
  let p : Nat := 480
  let A := WordBootLinked.front
  let D := suffix T (frontWith attach).length ret tail
  let E := A++stage A.length
  let U := WordRAM.Native.Launch.start (p+61)
  have ap : A.length=p := WordBootLinked.length
  have ep : E.length=p+61 := by rw [List.length_append,WordRAM.Native.Low32.Seed.Gate.Serial.Attach.length,ap]
  have fp : (frontWith attach).length=p+87 := by
    rw [frontWith,List.length_append,length,WordBootLinked.length]
  have eq : WordBootWithPrices.program T attach ret tail=E++U++D := by
    unfold WordBootWithPrices.program
    rw [←WordRAM.FieldCPU.Gauss.tail]
    simp only [frontWith,attach,ap,A,D,E,U,List.append_assoc]
  obtain ⟨x,R,a,t0,f0,hx',addr',pr,low,seedData⟩ :=
    WordRAM.Native.Low32.Seed.Gate.Serial.Attach.runRich (C:=C) (I:=I) (file:=H) (r:=span u+1) A (U++D)
      (by rw [ap]; exact small.down (by decide : 540≤566))
      (small.down (by decide : 66≤566)) field hx sz addr large even legal ok word correct bounded price (by omega)
  have mAt : labelAt (lower b C x) (.reg 0)=u.m :=
    lower_reg hx'.height small_zero (sz.down (hx'.height ▸ addr'.2 0))
  have gAt : labelAt (lower b C x) (.reg 1)=u.g :=
    lower_reg hx'.width (small.down (by decide : 1≤566)) (sz.down (hx'.width ▸ addr'.2 1))
  have jAt : labelAt (lower b C x) (.reg 4)=count u :=
    lower_reg hx'.count (small.down (by decide : 4≤566)) (sz.down (hx'.count ▸ addr'.2 4))
  have gpos : 0<u.g := by have n := legal.2.1; unfold Input.n at n; omega
  obtain ⟨S,fee,t1,f1,base⟩ := WordRAM.Native.Launch.bootstrap (C:=C) (I:=I) (σ:=lower b C x) (H:=R)
    E D (by rw [ep]; exact small) large gpos basis space cap mAt gAt jAt pr.correct bounded
  rw [ap] at t0
  have t0' : Run C I (WordBootWithPrices.program T attach ret tail)
      (atPC (lower b C z) H 480) (.step (atPC (lower b C x) R (p+61))) a := by
    rw [eq]
    simpa only [E,ap,List.append_assoc] using t0
  have t1' : Run C I (WordBootWithPrices.program T attach ret tail)
      (atPC (lower b C x) R (p+61)) (.step (atPC (lower b C x) S (frontWith attach).length)) fee := by
    rw [ep] at t1
    rw [eq,fp]
    exact t1
  exact ⟨x,S,a+fee,t0'.append t1',by unfold cost; omega,hx',addr',
    low_stays ok low base.keep,seed_stays ok seedData base.keep,R,base⟩

theorem linked (ret : Nat) (tail : List Code) (legal : u.Legal) (even : u.m%2=0) (large : 4≤u.m)
    (ok : Good T sc u (boot T sc u)) {w : Nat→Int} {W K : Nat}
    (bounded : ∀ i<u.g,(w i).natAbs≤W) (correct : WordBootWeightSpec.weightsOK u sc w)
    (space : Small b (WordBootWinner.budget u+59*u.m*u.n))
    (room : Small b 566) (field : Small b ((u.m+1)*span u+2))
    (price : Small b (2*(2*(u.g*W)+W+1))) (basis : Small b (6*grand u))
    (mainSpace : Small b K) (mainCap : 2*(u.g*W)+2≤K)
    (cap : Small b (ceiling T (frontWith attach) tail ret
      (max (WordBootWinner.budget u+59*u.m*u.n) u.n)+charge u)) :
    ∃ (x : Ctrl F P) (H : File b) (Y : Tape F) (q : Nat),
      Run C (rom b C u w) (WordBootWithPrices.program T attach ret tail) (cold C (rom b C u w))
        (.step (state C H (pack x Y ret))) q ∧
      q≤1743*u.m*u.n+32*u.g+16*(u.m/2)+38+cost u+charge u ∧ Ready ok w K H ∧
      Result T u x b (ceiling T (frontWith attach) tail ret
        (max (WordBootWinner.budget u+59*u.m*u.n) u.n)+charge u) (seed ok).x.line Y := by
  apply WordBootWithPrices.linked (stage:=attach) ret tail legal even large ok bounded correct space
    (room.down (by decide : 479≤566)) price cap (Ready ok w K)
  intro z H hz weights ad
  exact prepare ret tail legal even large ok space ad hz room field weights bounded correct price
    basis mainSpace mainCap

#print axioms linked
end WordBootBasis
