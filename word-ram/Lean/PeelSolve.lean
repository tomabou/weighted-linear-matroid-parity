import PeelLoop
import PortPeelABI
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! End-to-end physical support peel at the bank-program level. The
exclusive endpoint stores a link back to the start of the queue, for
a separate pass after the cursor has reached the end. -/
namespace PeelSolve
open Lean.Grind PeelCode PeelArray PeelBoard PeelLoop PeelImage
open RollCode (Tape)
open FiveStore (Store eval)
open TensorBlocks (Table)
variable {F : Type} [Field F] [DecidableEq F] {s : Store F} {x : Tape F} {t : Table}
  {m : Nat → Nat} {R C : List Nat} {N D P k : Nat} {xs : Pairs}

def cmd : Cmd := .atom (.mov 5 4) ;;ₘ .atom (.mov 4 3) ;;ₘ PeelInit.cmd ;;ₘ PeelLoop.loop ;;ₘ .atom (.save 7 6)
set_option maxRecDepth 5000 in
theorem checked : ok cmd=true := by decide

def steps (L : Nat) := 200*(L+1)^2
theorem total (L : Nat) :
    1+(1+(PeelInit.units L L + (L*(36*L+41)+1+1)))≤steps L := by
  unfold PeelInit.units steps
  simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
  rw [Nat.mul_comm L 5,←Nat.mul_assoc L 5,←Nat.mul_assoc L 36,Nat.mul_comm L 36,Nat.mul_comm L 5,Nat.mul_assoc 36,Nat.mul_assoc 5]
  omega

theorem saveWords {a : Nat → Nat} {h : Nat} (v : words a h xs)
    {b : Nat → Nat} (g : ∀ i, h≤i → i<h+2*xs.length → b i=a i) :
    words b h xs := by
  induction xs generalizing h with
  | nil => exact trivial
  | cons e xs ih =>
    obtain ⟨i,j⟩ := e
    rw [List.length_cons] at g
    exact ⟨(g _ (by omega) (by omega)).trans v.1,(g _ (by omega) (by omega)).trans v.2.1,
      ih v.2.2 (fun _ _ _ => g _ (by omega) (by omega))⟩

structure Result (P : Nat) (xs : Pairs) (b : State) : Prop where
  start : b.r 6=P+3*xs.length
  stop : b.r 7=P+5*xs.length
  link : b.a (P+5*xs.length)=P+3*xs.length
  data : words b.a (P+3*xs.length) xs

def limit (P L : Nat) := P+5*L+1

set_option maxHeartbeats 1000000 in
theorem run (data : PortPeelABI.Input t N D P R C x)
    (nd : (R++C).Nodup) (unique : ParityNonzero.Only (eval s) R C m)
    (small : ∀ i, i∈R++C → i<N) (found : PortForcedMatch.solve (eval s) R C=some (xs,k)) :
    ∃ y, Run (scope s N P (limit P R.length)) cmd (PeelImage.begin x) y (steps R.length) ∧
      xs.length=R.length ∧ Result P xs y := by
  let e := scope s N P (limit P R.length)
  let p := P+R.length
  let d := p+C.length
  let a := d+R.length
  have initial := PortForcedMatch.begin nd unique
  have len : C.length=R.length := by simpa using initial.paired.length_eq
  have lo : e.lo=P := rfl
  have hi : e.hi=P+5*R.length+1 := rfl
  have pos : p=P+R.length := rfl
  have stop : d=p+C.length := rfl
  have base : a=d+R.length := rfl
  have sr : bound e.N R := fun i h => small _ (List.mem_append.mpr (.inl h))
  have sc : bound e.N C := fun i h => small _ (List.mem_append.mpr (.inr h))
  let r0 := PeelImage.begin x
  let r1 := r0.set 5 (r0.r 4)
  let r2 := r1.set 4 (r1.r 3)
  obtain ⟨z,g,o⟩ := PeelInit.run (e:=e) (x:=r2) (p:=P) (q:=p) (d:=d)
    (by unfold Fits;omega) (by unfold Fits;omega) (by unfold Fits;omega)
    (by omega) rfl sr sc data.rows data.cols data.first data.middle data.middle data.last
  have act : Active e P p d a a R C C z :=
    ⟨o.r0,o.r1,o.c0,o.c1,o.first,o.next,o.d0,o.d1,o.one,o.rows,o.cols,o.counts⟩
  have room : Space e P p d a a R C :=
    ⟨Nat.le_of_eq lo,by omega,by omega,by omega,Nat.le_refl _,by omega,len,sr,sc⟩
  obtain ⟨ys,l,ans,perm,_⟩ := PortForcedMatch.peel nd unique initial
  rw [PortForcedMatch.solve,ans,Option.map_some] at found
  cases found
  have yl : ys.length=R.length := by simpa using perm.length_eq
  obtain ⟨y,r,v⟩ := PeelLoop.run nd unique initial room act ans
  have head : y.r 6=P+3*ys.length := by rw [v.first];omega
  have last : y.r 7=P+5*ys.length := by rw [v.next];omega
  let u := y.store (y.r 7) (y.r 6)
  have sl : e.valid (y.r 7) := by unfold Scope.valid;omega
  rw [len] at g
  refine ⟨u,((Run.mov e r0 5 4).seq ((Run.mov e r1 4 3).seq (g.seq (r.seq (Run.save y 7 6 sl))))).mono (total _),yl,head,last,?_,?_⟩
  · simp [u,last,head]
  have eq : P+3*ys.length=a := by omega
  rw [eq]
  exact saveWords v.data (fun i _ _ => by simp [u,show i≠y.r 7 by omega])

#print axioms checked
#print axioms total
#print axioms run
end PeelSolve
