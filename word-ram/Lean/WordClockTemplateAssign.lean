import WordClockTemplateMeasure
namespace WordAudit.Clock.Template
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
set_option maxHeartbeats 900000
set_option maxRecDepth 4400
variable {b f pc n D N i j k:Nat} {s t:Slots}
    {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {prog:List Code} {σ τ υ:State b f} {H:File b}
    {up lane:Bool} {a d:Nat}


def assign:= plusBy 20 17 19 28 ⋈ₛ plusBy 22 17 19 4 ⋈ₛ plusBy 23 17 19 90 ⋈ₛ plusBy 21 20 4 9 ⋈ₛ plusBy 34 20 18 4
def saved (i:Nat):=i≠9 ∧ i≠20 ∧ i≠21 ∧ i≠22 ∧ i≠23 ∧ i≠34
theorem assignAt (u0:Slots)
    (base:u0 17=D+11*N) (size:u0 19=N) (w:u0 4=2^level k)
    (height₀:u0 18=level k):
    ∃t,Paint assign u0 t (488*N+36*2^level k+16*level k+280) ∧
      t 20=D+39*N ∧ t 22=D+15*N ∧ t 23=D+101*N ∧
      t 21=D+39*N+9*2^level k ∧ t 34=D+39*N+4*level k ∧
      ∀i,saved i → t i=u0 i:=by
  obtain ⟨u1,g1,eq1,m1⟩:=addBy u0 20 17 19 28 (by decide) (by decide) (by decide)
  rw [size] at g1 eq1
  rw [base] at eq1
  obtain ⟨u2,g2,eq2,m2⟩:=addBy u1 22 17 19 4 (by decide) (by decide) (by decide)
  rw [m1 19 (by decide) (by decide)] at g2 eq2
  rw [size] at g2 eq2
  rw [m1 17 (by decide) (by decide),base] at eq2
  obtain ⟨u3,g3,eq3,m3⟩:=addBy u2 23 17 19 90 (by decide) (by decide) (by decide)
  rw [m2 19 (by decide) (by decide),m1 19 (by decide) (by decide)] at g3 eq3
  rw [size] at g3 eq3
  rw [m2 17 (by decide) (by decide),m1 17 (by decide) (by decide),base] at eq3
  obtain ⟨u4,g4,eq4,m4⟩:=addBy u3 21 20 4 9 (by decide) (by decide) (by decide)
  rw [m3 4 (by decide) (by decide),m2 4 (by decide) (by decide),m1 4 (by decide) (by decide)] at g4 eq4
  rw [w] at g4 eq4
  rw [m3 20 (by decide) (by decide),m2 20 (by decide) (by decide),eq1] at eq4
  obtain ⟨u5,g5,eq5,m5⟩:=addBy u4 34 20 18 4 (by decide) (by decide) (by decide)
  rw [m4 18 (by decide) (by decide),m3 18 (by decide) (by decide),m2 18 (by decide) (by decide),m1 18 (by decide) (by decide)] at g5 eq5
  rw [height₀] at g5 eq5
  rw [m4 20 (by decide) (by decide),m3 20 (by decide) (by decide),m2 20 (by decide) (by decide),eq1] at eq5
  refine ⟨u5,(g1.join (g2.join (g3.join (g4.join g5)))).le (by omega),?_,?_,?_,?_,by omega,?_⟩
  · rw [m5 20 (by decide) (by decide),m4 20 (by decide) (by decide),m3 20 (by decide) (by decide),m2 20 (by decide) (by decide)];omega
  · rw [m5 22 (by decide) (by decide),m4 22 (by decide) (by decide),m3 22 (by decide) (by decide)];omega
  · rw [m5 23 (by decide) (by decide),m4 23 (by decide) (by decide)];omega
  · rw [m5 21 (by decide) (by decide)];omega
  intro i h;unfold saved at h
  rw [m5 _ (by omega) (by omega),m4 _ (by omega) (by omega),m3 _ (by omega) (by omega),m2 _ (by omega) (by omega),m1 _ (by omega) (by omega)]
#print axioms assignAt
end WordAudit.Clock.Template
