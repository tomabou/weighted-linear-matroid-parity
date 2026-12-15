import WordThreadLoop
import WordFieldPortal

/-! Concrete placement into the shared field/release portal. The
23 instructions in front supply the entire candidate iterator. -/
namespace WordRAM.FieldCPU.Portal
open Native ParityCode Probe
open WordAudit.Foreign.Notify (segments)
open Joined (Exits)
open RollKernel (Recipe)
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

def retry (pc : Nat) (o : Exits) : Exits := { o with zero := pc+14, failed := pc+19 }

def roster (pc exit : Nat) :=
  Consult.save ++ (Consult.lead (pc+101) exit ++
    (Consult.save ++ Consult.repeatAt (pc+5)))

def stationed {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) (front : List Code)
    (o : Exits) (exit : Nat) (back : List Code) :=
  program a (front ++ roster front.length exit) (retry front.length o) back

theorem station {b k exit : Nat} {a : Recipe .rect (2*k) (4*k+1)}
    {front back : List Code} {o : Exits}
    (cap : Small b (front.length+133)) (stop : Small b exit) :
    let pc := front.length
    let q := stationed a front o exit back
    Map a b (pc+23) (retry pc o) q ∧
    Consult.Sequence a b (pc+5) (pc+101) (pc+114) (pc+14) (pc+23) exit q ∧
    Lines b pc Consult.save q := by
  let pc := front.length
  let q := stationed a front o exit back
  have len : (front ++ roster pc exit).length=pc+23 := by rw [List.length_append];rfl
  have placed : Map a b (pc+23) (retry pc o) q := by
    have m := assembled (a:=a) (front:=front++roster pc exit)
      (back:=back) (o:=retry pc o) (b:=b)
      (by rw [len];exact cap)
      (cap.down (show pc+19≤pc+133 by omega))
      (cap.down (show pc+14≤pc+133 by omega))
    rw [len] at m;exact m
  have more : Lines b pc (roster pc exit) q := by
    refine ⟨cap.down (show pc+23≤pc+133 by omega),?_⟩
    intro i hi
    unfold pc at hi
    unfold q stationed program executable library anchor pc
    simp only [List.append_assoc,List.getD,
      List.getElem?_append_right (Nat.le_add_right front.length i),Nat.add_sub_cancel_left,
      List.getElem?_append_left hi]
  unfold roster at more
  obtain ⟨first,rest⟩ := segments more
  obtain ⟨lead,rest⟩ := segments rest
  obtain ⟨again,inc⟩ := segments rest
  exact ⟨placed,⟨placed.pick,lead,again,inc,cap.down (by omega),stop⟩,first⟩

#print axioms station
end WordRAM.FieldCPU.Portal
