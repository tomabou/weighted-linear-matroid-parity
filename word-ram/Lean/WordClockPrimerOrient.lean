import WordClockPrimerPlace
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


theorem swapSeed (n p q:Nat):Foreign.Agenda.seed n p q=seed n p q:=by
  induction n generalizing p q with
  | zero=>rfl
  | succ n ih=>rw [Foreign.Agenda.seed,seed,ih]
def orientation:=copy 11 10 ⋈ₛ copy 13 15 ⋈ₛ clear 17 ⋈ₛ countDown
theorem orient (e:Begin s (mark D N g) (Shelf.cells D N) (links D N g)
    (lbuf D N g) (rbuf D N g) (height g)) (size:s 4=span g):
    ∃t,Paint orientation s t (6*height g+4) ∧
      t 11=Shelf.cells D N ∧ t 13=rbuf D N g ∧
      t 15=seed (height g) (lbuf D N g) (rbuf D N g) ∧ t 4=span g ∧
      ∀i,keep i→t i=s i:=by
  obtain ⟨a,u,eq,f⟩:=moved s 11 10
  obtain ⟨b,v,e2,k⟩:=moved a 13 15
  obtain ⟨c,w,e3,y⟩:=zeroed b 17
  obtain ⟨t,z,_,a15,_,l⟩:=alternate c (height g) (by
    rw [e3,y _ (by decide),k _ (by decide),f _ (by decide),e.stop];omega)
  have q (i:Nat) (a:i≠11 ∧ i≠13 ∧ i≠17):c i=s i:=
    (y _ a.2.2).trans ((k _ a.2.1).trans (f _ a.1))
  refine ⟨t,(u.join (v.join (w.join z))).le (by omega),?_,?_,?_,?_,?_⟩
  · rw [l _ (by decide) (by decide) (by decide) (by decide),y _ (by decide),k _ (by decide),eq,e.jobs]
  · rw [l _ (by decide) (by decide) (by decide) (by decide),y _ (by decide),e2,f _ (by decide),e.right]
  · rw [a15,q _ (by decide),q _ (by decide),e.left,e.right,swapSeed]
  · rw [l _ (by decide) (by decide) (by decide) (by decide),q _ (by decide),size]
  intro i a;unfold keep safe at a
  rw [l _ (by omega) (by omega) (by omega) (by omega),q _ (by omega)]

def finish:=decrement 5 4 ⋈ₛ plusBy 12 11 5 5 ⋈ₛ copy 8 15 ⋈ₛ plusBy 14 13 4 1 ⋈ₛ copy 21 8 ⋈ₛ plusBy 22 8 4 1

theorem finishAt (u0:Slots) (base:u0 11=Shelf.cells D N) (size:u0 4=span g)
    (buf:u0 13=rbuf D N g) (act:u0 15=seed (height g) (lbuf D N g) (rbuf D N g))
    (pos:0<g) (smallg:32*g≤N):
    ∃t,Paint finish u0 t (20*N+24) ∧
      t 11=Shelf.cells D N ∧ t 12=Shelf.cells D N+(5*span g-5) ∧
      t 8=seed (height g) (lbuf D N g) (rbuf D N g) ∧
      t 13=rbuf D N g ∧ t 14=rbuf D N g+span g ∧ t 21=t 8 ∧ t 22=t 8+span g ∧
      ∀i,keep i → t i=u0 i:=by
  have v:=Shelf.small g pos
  obtain ⟨u1,p1,e1,r1⟩:=lesser u0 5 4 (by decide) (by decide) (by decide) (by rw [size];omega)
  rw [size] at p1 e1
  obtain ⟨u2,p2,e2,r2⟩:=addBy u1 12 11 5 5 (by decide) (by decide) (by decide)
  rw [e1] at p2 e2
  rw [r1 11 (by decide) (by decide),base] at e2
  obtain ⟨u3,p3,e3,r3⟩:=moved u2 8 15
  rw [r2 15 (by decide) (by decide),r1 15 (by decide) (by decide),act] at e3
  obtain ⟨u4,p4,e4,r4⟩:=addBy u3 14 13 4 1 (by decide) (by decide) (by decide)
  rw [r3 4 (by decide),r2 4 (by decide) (by decide),r1 4 (by decide) (by decide),size] at p4 e4
  rw [r3 13 (by decide),r2 13 (by decide) (by decide),r1 13 (by decide) (by decide),buf] at e4
  obtain ⟨u5,p5,e5,r5⟩:=moved u4 21 8
  rw [r4 8 (by decide) (by decide),e3] at e5
  obtain ⟨u6,p6,e6,r6⟩:=addBy u5 22 8 4 1 (by decide) (by decide) (by decide)
  rw [r5 4 (by decide),r4 4 (by decide) (by decide),r3 4 (by decide),r2 4 (by decide) (by decide),r1 4 (by decide) (by decide),size] at p6 e6
  rw [r5 8 (by decide),r4 8 (by decide) (by decide),e3] at e6
  refine ⟨u6,(p1.join (p2.join (p3.join (p4.join (p5.join (p6)))))).le (by omega),?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [r6 11 (by decide) (by decide),r5 11 (by decide),r4 11 (by decide) (by decide),r3 11 (by decide),r2 11 (by decide) (by decide),r1 11 (by decide) (by decide),base]
  · rw [r6 12 (by decide) (by decide),r5 12 (by decide),r4 12 (by decide) (by decide),r3 12 (by decide),e2];omega
  · rw [r6 8 (by decide) (by decide),r5 8 (by decide),r4 8 (by decide) (by decide),e3]
  · rw [r6 13 (by decide) (by decide),r5 13 (by decide),r4 13 (by decide) (by decide),r3 13 (by decide),r2 13 (by decide) (by decide),r1 13 (by decide) (by decide),buf]
  · rw [r6 14 (by decide) (by decide),r5 14 (by decide),e4];simp
  · rw [r6 21 (by decide) (by decide),e5];rw [r6 _ (by decide) (by decide),r5 _ (by decide),r4 _ (by decide) (by decide),e3]
  · rw [e6];rw [r6 _ (by decide) (by decide),r5 _ (by decide),r4 _ (by decide) (by decide),e3];simp
  intro i m0;unfold keep safe at m0
  rw [r6 _ (by omega) (by omega),r5 _ (by omega),r4 _ (by omega) (by omega),r3 _ (by omega),r2 _ (by omega) (by omega),r1 _ (by omega) (by omega)]

#print axioms finishAt
end WordAudit.Clock.Agenda.Primer
