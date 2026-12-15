import WordBootRows

/-! Fixed first-search scan core, relocatable between its input loader
and the pivot constructor. No runtime instruction array proportional to
n is needed for the scan. -/
namespace WordBootProgram
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary ParityCode PortEvent
open PortController (grand loc span totalColumns Begin)
open ParityPriceDigits (count)
open WordBootRows (Program Footer Tail Panel)

def code (p done : Nat) : List Code :=
  WordBootCell.code p (p+16) (p+19) ++
  WordBootReplace.code (p+19) ++
  WordBootCursor.code p (p+26) ++
  [.ordinary (.lit (.reg 8) 0)] ++
  WordBootFooter.code (p+27) (p+34) ++
  WordBootRows.tailCode p done

theorem length (p done : Nat) : (code p done).length=38 := rfl

theorem placed (front back : List Code) (done : Nat) :
    Program (front++code front.length done++back) front.length (front.length+26) done := by
  let p := front.length
  let A := WordBootCell.code p (p+16) (p+19)
  let B := WordBootReplace.code (p+19)
  let D := WordBootCursor.code p (p+26)
  let J : List Code := [.ordinary (.lit (.reg 8) 0)]
  let K := WordBootFooter.code (p+27) (p+34)
  let T := WordBootRows.tailCode p done
  change Program (front++(A++B++D++J++K++T)++back) p (p+26) done
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · have e := WordBootCell.placed front (B++D++J++K++T++back) (p+16) (p+19)
    simpa only [List.append_assoc] using e
  · have base : (front++A).length=p+16 := by simp only [List.length_append,p]; rfl
    have e := WordBootReplace.placed (front++A) (D++J++K++T++back) (p+19)
    rw [base] at e
    simpa only [List.append_assoc] using e
  · have base : (front++A++B).length=p+19 := by
      simp only [List.length_append,p]
      rfl
    have e := WordBootCursor.placed (front++A++B) (J++K++T++back) p (p+26)
    rw [base] at e
    simpa only [List.append_assoc] using e
  · have base : (front++A++B++D).length+0=p+26 := by
      simp only [List.length_append,Nat.add_zero,p]
      rfl
    rw [←base]
    have e := WordBootCell.embedded (front++A++B++D) J (K++T++back) 0 (by decide)
    change _ = Code.ordinary (Inst.lit (Adr.reg 8) 0) at e
    simpa only [List.append_assoc] using e
  · have base : (front++A++B++D++J).length=p+26+1 := by
      simp only [List.length_append,p]
      rfl
    have e := WordBootFooter.placed (front++A++B++D++J) (T++back) (p+34)
    rw [base] at e
    simpa only [List.append_assoc] using e
  · constructor
    intro j hj
    have base : (front++A++B++D++J++K).length=p+26+8 := by
      simp only [List.length_append,p]
      rfl
    rw [←base]
    simpa only [List.append_assoc] using
      (WordBootCell.embedded (front++A++B++D++J++K) T back j hj)

variable {F P : Type} {u : Input F P} {b : Nat}

theorem word_addr (even : u.m%2=0)
    (size : Small b ((u.m+1)*span u+2)) :
    WordBootRows.addrs u b ∧
      (∀ i≤u.m, Small b (loc u i 0) ∧ Small b (loc u i 1)) ∧ Small b u.m := by
  have belt := totalColumns u even
  unfold grand at belt
  have hs : 2*count u+2*u.m=span u := by omega
  have suff : u.m*span u+span u+2=(u.m+1)*span u+2 := by rw [Nat.add_mul,Nat.one_mul]
  have rbound : u.m ≤ (u.m+1)*span u+2 := by
    have du : u.m ≤ span u := by unfold span; omega
    rw [←suff]
    omega
  refine ⟨?_,?_,size.down rbound⟩
  · intro i hi
    constructor
    · intro j hj
      apply size.down
      unfold loc
      have a := Nat.mul_le_mul_right (span u) (show i≤u.m by omega)
      rw [←suff]
      omega
    · intro j hj
      apply size.down
      rw [←suff]
      omega
  · intro i hi
    have a := Nat.mul_le_mul_right (span u) hi
    constructor <;> apply size.down <;> unfold loc <;> rw [←suff] <;> omega

theorem work_bound (rank : 0<u.m) (n : u.m≤u.n) :
    u.m*WordBootRows.perRow u ≤ 68*u.m*u.n := by
  have cg : count u≤u.n := by unfold count Input.n at *; omega
  have w : WordBootRows.perRow u≤68*u.n := by unfold WordBootRows.perRow; omega
  calc
    _ ≤ u.m*(68*u.n) := Nat.mul_le_mul_left u.m w
    _ = 68*u.m*u.n := by ac_rfl

section Native
variable {f : Nat} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] [LT P]
  [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {x : Ctrl F P}
  {C : Codec F f} {I : InputROM b f} {σ : State b f} {H : File b}

theorem scan (front back : List Code) (done : Nat)
    (codeRoom : Small b (front.length+37)) (regs : Small b 12)
    (size : Small b ((u.m+1)*span u+2))
    (start : Begin sc u x) (even : u.m%2=0) (rank : 0<u.m) (dim : u.m≤u.n)
    (pos : WordBootRow.Position u σ 0 0 0 u.g)
    (m : labelAt σ (.reg 6)=u.m) (panel : Panel C u x σ H) :
    ∃ (z : State b f) (T : File b) (i j fee : Nat),
      Run C I (front++code front.length done++back) (WordBootAuxCPU.atPC σ H front.length)
        (.step (WordBootAuxCPU.atPC z T done)) fee ∧ fee≤68*u.m*u.n ∧
      WordBootRow.Position u z u.m 0 i j ∧ i<u.m ∧ j<count u ∧
      First u x (gap u x i j) := by
  obtain ⟨addr,last,rr⟩ := word_addr even size
  have cr := codeRoom.down (show front.length+25≤front.length+37 by omega)
  have cf : Small b (front.length+26+11) := by simpa only [Nat.add_assoc] using codeRoom
  obtain ⟨z,T,i,j,q,run,fee,pos',vi,vj,first⟩ :=
    WordBootRows.from_begin (placed front back done) cr cf regs start addr last rr even rank pos m panel
  exact ⟨z,T,i,j,q,run,Nat.le_trans fee (work_bound rank dim),pos',vi,vj,first⟩
end Native

#print axioms scan
#print axioms placed
#print axioms word_addr
#print axioms work_bound
end WordBootProgram
