import WordClockBlock

namespace WordBootWiredImage
open WordRAM WordRAM.Native WordRAM.FieldCPU

open WordRAM.FieldCPU.Repair.Reseat (At image returnPc sizeOfRead placeLen)
open Native.Probe (Lines)
open RollKernel (Recipe)
set_option maxRecDepth 9100
set_option maxHeartbeats 400000
variable {b k resume stop done hit : Nat} {a : Recipe .rect (2*k) (4*k+1)}
   {init beforeContact back text extra gap:List Code} 

structure BoundEnd (text:List Code) (pc q:Nat) : Prop where
  count:pc+text.length=q
theorem BoundEnd.step {xs ys:List Code} {pc q n:Nat} (m:BoundEnd (xs++ys) pc q) (e:xs.length=n):
    BoundEnd ys (pc+n) q:= by
  have h:=m.count
  rw [List.length_append,e,←Nat.add_assoc] at h
  exact ⟨h⟩

theorem BoundEnd.last {xs:List Code} {pc q n:Nat} (m:BoundEnd xs pc q) (e:xs.length=n):
    q=pc+n:=by
  exact m.count.symm.trans (congrArg (pc+·) e)

theorem countImage (a : Recipe .rect (2*k) (4*k+1)) (z done q : Nat)
    (h:BoundEnd (image a z done) z q) : q=returnPc a z+1 := by
  unfold image at h
  simp only [List.append_assoc] at h
  have s0:=h.step (xs:=WordAudit.Clock.Heap.read (z+8)) (n:=8) rfl
  have s1:=s0.step (n:=7) rfl
  have s2:=s1.step (n:=6) rfl
  have s3:=s2.step (n:=5) rfl
  have s4:=s3.step (n:=8) rfl
  have s5:=s4.step (n:=7) rfl
  have s6:=s5.step (n:=6) rfl
  have s7:=s6.step (n:=4) rfl
  have s8:=s7.step (n:=6) rfl
  have s9:=s8.step (n:=3) rfl
  have s10:=s9.step (n:=13) rfl
  have s11:=s10.step (n:=25) (placeLen _ _ _)
  have s12:=s11.step (n:=11) rfl
  have s13:=s12.step (n:=11) rfl
  have s14:=s13.step (n:=5) rfl
  have s15:=s14.step (n:=sizeOfRead a+1) (placeLen _ _ _)
  exact s15.last (n:=1) rfl

theorem imageLength (a : Recipe .rect (2*k) (4*k+1)) (z done : Nat):
    z+(image a z done).length=returnPc a z+1:=countImage a z done _ ⟨rfl⟩

#print axioms imageLength
end WordBootWiredImage

