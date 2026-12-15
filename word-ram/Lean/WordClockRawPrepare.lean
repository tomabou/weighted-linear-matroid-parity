import WordClockShift
import WordClockRawScan
namespace WordAudit.Clock.Raw
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
set_option maxHeartbeats 900000
set_option maxRecDepth 4400
variable {b f pc n D N i j k:Nat} {s t:Slots}
    {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {prog:List Code} {σ τ υ:State b f} {H:File b}
    {up lane:Bool} {a d:Nat}


variable {xs:List Nat} {mark addr value:Nat→Nat} {p q low cap key:Nat} {packed:Bool}
set_option linter.unusedSimpArgs false


structure Ready (s:Slots) (D N p:Nat) (xs:List Nat) (addr value mark:Nat→Nat):Prop where
  low:24<D+11*N
  size:xs.length≤N
  zero:s 2=0
  base:s 17=D+11*N
  last:s 18=xs.length
  sizeAt:s 19=N
  hint:s 20=p+N
  map:Table s (D+15*N) (D+80*N) xs addr value mark

def leave (i:Nat):Prop:=i<7 ∨ (17≤i ∧ i≠22)

theorem Ready.next (h:Ready s D N p xs addr value mark)
    (m:∀i,leave i → i<D+80*N → t i=s i):
    Ready t D N p xs addr value mark:=by
  have:=h.low
  refine ⟨h.low,h.size,(m 2 (by unfold leave;decide) (by omega)).trans h.zero,
    (m 17 (by unfold leave;decide) (by omega)).trans h.base,
    (m 18 (by unfold leave;decide) (by omega)).trans h.last,
    (m 19 (by unfold leave;decide) (by omega)).trans h.sizeAt,
    (m 20 (by unfold leave;decide) (by omega)).trans h.hint,?_⟩
  intro j i yes
  obtain ⟨a,b,c,d,e,f,g,h,k⟩:=h.map j i yes
  rw [m _ (by unfold leave;omega) b,m _ (by unfold leave;omega) (by omega),
      m _ (by unfold leave;omega) e,m _ (by unfold leave;omega) h]
  exact ⟨a,b,c,d,e,f,g,h,k⟩

def flags:=clear 15 ⋈ₛ inc 15 ⋈ₛ inc 15 ⋈ₛ copy 16 9
def init (m:Nat):=Agenda.Selector.load 7 17 4 ⋈ₛ Template.plusBy 8 7 18 1 ⋈ₛ
  Agenda.Selector.load 13 20 1 ⋈ₛ Agenda.Selector.load 9 17 m ⋈ₛ flags

theorem prepare (h:Ready s D N p xs addr value mark) (m:Nat) (small:m≤75):
    ∃t, Paint (init m) s t (100*N+20) ∧ t 7=D+15*N ∧ t 8=D+15*N+xs.length ∧
    t 9=D+11*N+m*N ∧ t 13=p+2*N ∧ t 15=2 ∧ t 16=t 9 ∧ ∀i,leave i → t i=s i:=by
  obtain ⟨s1,g1,e1,r1⟩:=Agenda.Selector.plus s 7 17 4 (by decide) (by decide)
  obtain ⟨s2,g2,e2,r2⟩:=Template.addBy s1 8 7 18 1 (by decide) (by decide) (by decide)
  obtain ⟨s3,g3,e3,r3⟩:=Agenda.Selector.plus s2 13 20 1 (by decide) (by decide)
  obtain ⟨s4,g4,e4,r4⟩:=Agenda.Selector.plus s3 9 17 m (by decide) (by decide)
  rw [h.sizeAt] at g1 e1
  rw [h.base] at e1
  rw [r1 18 (by decide) (by decide),h.last] at g2 e2
  rw [e1] at e2
  rw [r2 19 (by decide) (by decide),r1 19 (by decide) (by decide),h.sizeAt] at g3 e3
  rw [r2 20 (by decide) (by decide),r1 20 (by decide) (by decide),h.hint] at e3
  rw [r3 19 (by decide) (by decide),r2 19 (by decide) (by decide),r1 19 (by decide) (by decide),h.sizeAt] at g4 e4
  rw [r3 17 (by decide) (by decide),r2 17 (by decide) (by decide),r1 17 (by decide) (by decide),h.base] at e4
  have end0:∃t,Paint flags s4 t 4 ∧ t 15=2 ∧ t 16=t 9 ∧ ∀i,i≠15 → i≠16 → t i=s4 i:=by
    refine ⟨_,⟨_,Draw.join (Draw.op _ (.zero 15)) (Draw.join (Draw.op _ (.inc 15)) (Draw.join (Draw.op _ (.inc 15)) (Draw.op _ (.mov (.reg 16) (.reg 9))))),by decide⟩,rfl,rfl,?_⟩
    intro i a b;simp [action,Foreign.Weave.target,port,write,a,b]
  obtain ⟨t,g5,q,z,r5⟩:=end0
  have:=h.size
  have mx:=Nat.mul_le_mul_right N (show m+4≤79 by omega)
  refine ⟨t,(g1.join (g2.join (g3.join (g4.join g5)))).le (by omega),?_,?_,?_,?_,q,z,?_⟩
  · rw [r5 _ (by decide) (by decide),r4 _ (by decide) (by decide),r3 _ (by decide) (by decide),r2 _ (by decide) (by decide)];omega
  · rw [r5 _ (by decide) (by decide),r4 _ (by decide) (by decide),r3 _ (by decide) (by decide)];omega
  · exact (r5 _ (by decide) (by decide)).trans e4
  · rw [r5 _ (by decide) (by decide),r4 _ (by decide) (by decide)];omega
  intro i u;unfold leave at u
  rw [r5 _ (by omega) (by omega),r4 _ (by omega) (by omega),r3 _ (by omega) (by omega),
      r2 _ (by omega) (by omega),r1 _ (by omega) (by omega)]
#print axioms prepare
end WordAudit.Clock.Raw
