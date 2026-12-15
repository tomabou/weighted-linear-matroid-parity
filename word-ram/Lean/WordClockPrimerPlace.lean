import WordClockPrimerUtil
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


def keep (i:Nat):Prop:=safe i ∨ 23≤i

def placement:=plusBy 12 10 4 5 ⋈ₛ plusBy 12 12 18 3 ⋈ₛ plusBy 3 12 4 6 ⋈ₛ copy 14 3 ⋈ₛ inc 14 ⋈ₛ plusBy 15 14 4 1

theorem place (u0:Slots) (base:u0 10=Shelf.cells D N) (size:u0 4=span g)
    (level:u0 18=height g) (pos:0<g) (smallg:32*g≤N):
    ∃t,Paint placement u0 t (32*N+50) ∧
      Begin t (mark D N g) (Shelf.cells D N) (links D N g) (lbuf D N g) (rbuf D N g) (height g) ∧
      t 4=span g ∧ ∀i,keep i → t i=u0 i:=by
  have v:=Shelf.small g pos
  obtain ⟨u1,p1,e1,r1⟩:=addBy u0 12 10 4 5 (by decide) (by decide) (by decide)
  rw [size] at p1 e1
  rw [base] at e1
  obtain ⟨u2,p2,e2,r2⟩:=addBy u1 12 12 18 3 (by decide) (by decide) (by decide)
  rw [r1 18 (by decide) (by decide),level] at p2 e2
  rw [e1] at e2
  obtain ⟨u3,p3,e3,r3⟩:=addBy u2 3 12 4 6 (by decide) (by decide) (by decide)
  rw [r2 4 (by decide) (by decide),r1 4 (by decide) (by decide),size] at p3 e3
  rw [e2] at e3
  obtain ⟨u4,p4,e4,r4⟩:=moved u3 14 3
  rw [e3] at e4
  obtain ⟨u5,p5,e5,r5⟩:=tick u4 14
  rw [e4] at e5
  obtain ⟨u6,p6,e6,r6⟩:=addBy u5 15 14 4 1 (by decide) (by decide) (by decide)
  rw [r5 4 (by decide),r4 4 (by decide),r3 4 (by decide) (by decide),r2 4 (by decide) (by decide),r1 4 (by decide) (by decide),size] at p6 e6
  rw [e5] at e6
  refine ⟨u6,(p1.join (p2.join (p3.join (p4.join (p5.join (p6)))))).le (by omega),⟨?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · rw [r6 3 (by decide) (by decide),r5 3 (by decide),r4 3 (by decide),e3];rfl
  · rw [r6 10 (by decide) (by decide),r5 10 (by decide),r4 10 (by decide),r3 10 (by decide) (by decide),r2 10 (by decide) (by decide),r1 10 (by decide) (by decide),base]
  · rw [r6 12 (by decide) (by decide),r5 12 (by decide),r4 12 (by decide),r3 12 (by decide) (by decide),e2];rfl
  · rw [r6 14 (by decide) (by decide),e5];rfl
  · rw [e6];simp [rbuf,lbuf,mark,Shelf.links]
  · rw [r6 18 (by decide) (by decide),r5 18 (by decide),r4 18 (by decide),r3 18 (by decide) (by decide),r2 18 (by decide) (by decide),r1 18 (by decide) (by decide),level]
  · rw [r6 4 (by decide) (by decide),r5 4 (by decide),r4 4 (by decide),r3 4 (by decide) (by decide),r2 4 (by decide) (by decide),r1 4 (by decide) (by decide),size]
  intro i m0;unfold keep safe at m0
  rw [r6 _ (by omega) (by omega),r5 _ (by omega),r4 _ (by omega),r3 _ (by omega) (by omega),r2 _ (by omega) (by omega),r1 _ (by omega) (by omega)]

#print axioms place
end WordAudit.Clock.Agenda.Primer
