import PeelProbe
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! A constant-size controller for a checked peeling command. Every
elementary step is charged at most the cost of a single support query.
That overcharges pointer moves but keeps the same quadratic bound. -/
namespace PeelMachine
open Lean.Grind PeelCode PeelImage ParityCode ParityRectRun
open RollCode (Tape pack branch)
open TensorBlocks (Table)
open FiveStore (Store)
open PeelProbe (fee)

def size (t : Table) : Cmd → Nat
  | .atom _ => 1
  | .probe _ _ => PeelProbe.span t
  | .seq l r => size t l+size t r
  | .loop _ _ c => 1+size t c+1

def emit (t : Table) : Cmd → Nat → Program
  | .atom a,_ => [instr a]
  | .probe up d,pc => PeelProbe.block t up d pc
  | .seq l r,pc => emit t l pc ++ emit t r (pc+size t l)
  | .loop i j c,pc => branch (22+i) (22+j) (pc+(1+size t c+1)) ::
      (emit t c (pc+1) ++ [.jump pc])

theorem length (t : Table) (c : Cmd) (pc : Nat) :
    (emit t c pc).length=size t c := by
  induction c generalizing pc <;> simp_all [emit,size,PeelProbe.length];omega

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  (sc : Scalars P) (u : Input F P) (ctrl : Ctrl F P) (front back : Program)
  {x y : Tape F} {t : Table} {s : Store F} {N w D p q m : Nat} {b b' : State} {c : Cmd}

set_option maxHeartbeats 1500000 in
theorem machine (e : Run (scope s N p q) c b b' m) (good : ok c=true)
    (im : Image t s N w D p q x y b) (cap : N≤64*w*w) :
    ∃ z j, Segment (code (front ++ emit t c front.length ++ back) sc u)
      (pack ctrl y front.length) (pack ctrl z (front.length+size t c)) j ∧ j≤m*fee t w ∧
      Image t s N w D p q x z b' := by
  have f : 1≤fee t w := by unfold fee;omega
  induction e generalizing front back y with
  | atom b a safe =>
    simp only [emit,size,List.append_assoc,List.cons_append,List.nil_append]
    exact ⟨_,_,.go (PeelProbe.atomic sc u ctrl _ _ _ _) (.stay _),by simpa using f,im.move good safe⟩
  | probe b up d l r =>
    simp only [emit,size,Nat.one_mul]
    exact PeelProbe.probe sc u ctrl front back up im cap (by simpa [ok] using good) l r
  | @seq b c z l r m n _ _ ih jh =>
    simp only [ok,Bool.and_eq_true] at good
    obtain ⟨y',i,a,h,p⟩ := ih front (emit t r (front.length+size t l)++back) good.1 im
    obtain ⟨y'',j,b,k,q⟩ := jh (front++emit t l front.length) back good.2 p
    simp only [List.length_append,length,List.append_assoc,Nat.add_assoc] at a b
    simp only [emit,size,List.append_assoc]
    exact ⟨_,_,QuadDetCompiler.join a b,by rw [Nat.add_mul];omega,q⟩
  | @stop b i j c done =>
    simp [ok] at good
    have h : y.ix (22+j)≤y.ix (22+i) := by rw [im.reg _ good.1.2,im.reg _ good.1.1];exact done
    simp only [emit,size,List.append_assoc,List.cons_append,Nat.one_mul]
    exact ⟨_,_,.go (RollCode.halt sc u _ _ _ _ _ _ _ h) (.stay _),f,im⟩
  | @again b b' b'' i j m n c go _ _ ih jh =>
    have cert := good
    simp [ok] at cert
    have h : y.ix (22+i)<y.ix (22+j) := by rw [im.reg _ cert.1.1,im.reg _ cert.1.2];exact go
    let test := branch (22+i) (22+j) (front.length+(1+size t c+1))
    let start := front ++ [test]
    let middle := start ++ emit t c (front.length+1)
    have branchStep := RollCode.enter sc u front (emit t c (front.length+1) ++ Inst.jump front.length::back)
      ctrl y (22+i) (22+j) (front.length+(1+size t c+1)) h
    obtain ⟨y',k,inside,l,r⟩ := ih start (Inst.jump front.length::back) cert.2 im
    have loopBack := RollCode.jumpTo sc u middle back ctrl y' front.length
    obtain ⟨y'',v,more,a,b⟩ := jh front back good r
    simp only [middle,start,test,List.length_append,length,List.length_cons,List.length_nil,
      List.append_assoc,List.cons_append,List.nil_append,emit,size] at inside loopBack more ⊢
    rw [show front.length+(0+1)+size t c=front.length+(size t c+1) by omega] at inside
    have rest := Segment.go loopBack more
    have body := QuadDetCompiler.join inside rest
    exact ⟨_,_,.go branchStep body,by rw [Nat.add_mul,Nat.add_mul];omega,b⟩
  | mono _ le ih =>
    obtain ⟨z,j,e,l,h⟩ := ih front back good im
    exact ⟨z,j,e,Nat.le_trans l (Nat.mul_le_mul_right _ le),h⟩

#print axioms length
#print axioms machine
end PeelMachine
