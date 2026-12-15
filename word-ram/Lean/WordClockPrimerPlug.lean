import WordClockPrimerOrient
namespace WordAudit.Clock.Agenda.Primer
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
set_option maxHeartbeats 2400000
set_option maxRecDepth 4400
variable {b f pc n D N i j k:Nat} {s t:Slots}
    {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {prog:List Code} {σ τ υ:State b f} {H:File b}
    {up lane:Bool} {a d:Nat}



open Shelf (height span lbuf rbuf mark links cells)
open WordAudit.Foreign.Agenda (seed)
open WordAudit.Clock.Template (plusBy addBy)
variable {g h z m p q:Nat}
set_option linter.unusedSectionVars false


def stay (i:Nat):=safe i ∨ i=8 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=21 ∨ i=22
def sockets:=copy 6 23 ⋈ₛ copy 7 24 ⋈ₛ copy 20 25 ⋈ₛ copy 26 20 ⋈ₛ dropN 24 20 19 ⋈ₛ plusBy 17 11 19 15 ⋈ₛ plusBy 18 11 19 11 ⋈ₛ plusBy 25 11 19 14

theorem plug (u0 s:Slots) (u1a:u0 23=s 8) (u1b:u0 24=s 9) (u1c:u0 25=p+N)
    (base:u0 11=Shelf.cells D N) (size:u0 19=N) (maxp:p≤52*N):
    ∃t,Paint sockets u0 t (370*N+100) ∧ t 6=s 8 ∧ t 7=s 9 ∧ t 20=p+N ∧
      t 17=D+57*N ∧ t 18=D+53*N ∧ t 24=p ∧ t 25=D+56*N ∧ t 26=p+N ∧
      ∀i,stay i → t i=u0 i:=by
  obtain ⟨u1,p1,e1,r1⟩:=moved u0 6 23
  rw [u1a] at e1
  obtain ⟨u2,p2,e2,r2⟩:=moved u1 7 24
  rw [r1 24 (by decide),u1b] at e2
  obtain ⟨u3,p3,e3,r3⟩:=moved u2 20 25
  rw [r2 25 (by decide),r1 25 (by decide),u1c] at e3
  obtain ⟨u4,p4,e4,r4⟩:=moved u3 26 20
  rw [e3] at e4
  obtain ⟨u5,p5,e5,r5⟩:=diff u4 24 20 19 (by decide) (by decide) (by decide) p (by rw [r4 19 (by decide),r3 19 (by decide),r2 19 (by decide),r1 19 (by decide),size,r4 20 (by decide),e3];omega)
  obtain ⟨u6,p6,e6,r6⟩:=addBy u5 17 11 19 15 (by decide) (by decide) (by decide)
  rw [r5 19 (by decide) (by decide),r4 19 (by decide),r3 19 (by decide),r2 19 (by decide),r1 19 (by decide),size] at p6 e6
  rw [r5 11 (by decide) (by decide),r4 11 (by decide),r3 11 (by decide),r2 11 (by decide),r1 11 (by decide),base] at e6
  obtain ⟨u7,p7,e7,r7⟩:=addBy u6 18 11 19 11 (by decide) (by decide) (by decide)
  rw [r6 19 (by decide) (by decide),r5 19 (by decide) (by decide),r4 19 (by decide),r3 19 (by decide),r2 19 (by decide),r1 19 (by decide),size] at p7 e7
  rw [r6 11 (by decide) (by decide),r5 11 (by decide) (by decide),r4 11 (by decide),r3 11 (by decide),r2 11 (by decide),r1 11 (by decide),base] at e7
  obtain ⟨u8,p8,e8,r8⟩:=addBy u7 25 11 19 14 (by decide) (by decide) (by decide)
  rw [r7 19 (by decide) (by decide),r6 19 (by decide) (by decide),r5 19 (by decide) (by decide),r4 19 (by decide),r3 19 (by decide),r2 19 (by decide),r1 19 (by decide),size] at p8 e8
  rw [r7 11 (by decide) (by decide),r6 11 (by decide) (by decide),r5 11 (by decide) (by decide),r4 11 (by decide),r3 11 (by decide),r2 11 (by decide),r1 11 (by decide),base] at e8
  refine ⟨u8,(p1.join (p2.join (p3.join (p4.join (p5.join (p6.join (p7.join (p8)))))))).le (by omega),?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [r8 6 (by decide) (by decide),r7 6 (by decide) (by decide),r6 6 (by decide) (by decide),r5 6 (by decide) (by decide),r4 6 (by decide),r3 6 (by decide),r2 6 (by decide),e1]
  · rw [r8 7 (by decide) (by decide),r7 7 (by decide) (by decide),r6 7 (by decide) (by decide),r5 7 (by decide) (by decide),r4 7 (by decide),r3 7 (by decide),e2]
  · rw [r8 20 (by decide) (by decide),r7 20 (by decide) (by decide),r6 20 (by decide) (by decide),r5 20 (by decide) (by decide),r4 20 (by decide),e3]
  · rw [r8 17 (by decide) (by decide),r7 17 (by decide) (by decide),e6];unfold Shelf.cells;omega
  · rw [r8 18 (by decide) (by decide),e7];unfold Shelf.cells;omega
  · rw [r8 24 (by decide) (by decide),r7 24 (by decide) (by decide),r6 24 (by decide) (by decide),e5]
  · rw [e8];unfold Shelf.cells;omega
  · rw [r8 26 (by decide) (by decide),r7 26 (by decide) (by decide),r6 26 (by decide) (by decide),r5 26 (by decide) (by decide),e4]
  intro i m0;unfold stay safe at m0
  rw [r8 _ (by omega) (by omega),r7 _ (by omega) (by omega),r6 _ (by omega) (by omega),r5 _ (by omega) (by omega),r4 _ (by omega),r3 _ (by omega),r2 _ (by omega),r1 _ (by omega)]

#print axioms plug
end WordAudit.Clock.Agenda.Primer
