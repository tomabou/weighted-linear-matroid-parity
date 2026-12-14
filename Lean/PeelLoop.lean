import PeelRepack
import PeelCut
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Follow the exact specification order by a fixed in-place loop.
The proof input certifies success, but neither the matching nor its
witness cells are available to the machine. -/
namespace PeelLoop
open Lean.Grind PeelCode PeelArray PeelBoard PortForcedMatch ParityNonzero
open FiveStore (Store eval)
open PeelImage (scope)

abbrev Pairs := List (Nat × Nat)
def words (v : Nat → Nat) (h : Nat) : Pairs → Prop
  | [] => True
  | (i,j)::xs => v h=i ∧ v (h+1)=j ∧ words v (h+2) xs

def loop := Cmd.loop 2 3 PeelRepack.step

structure Done (a h : Nat) (xs : Pairs) (x y : State) : Prop where
  prior : ∀ k, a≤k → k<h → y.a k=x.a k
  data : words y.a h xs
  first : y.r 6=a
  next : y.r 7=h+2*xs.length
  len : xs.length=x.r 3-x.r 2

variable {F : Type} [Field F] [DecidableEq F] {s : Store F}
  {m : Nat → Nat} {R C S T : List Nat} {x : State}
  {N low high p q d a h k : Nat} {xs : Pairs}

set_option maxHeartbeats 1400000 in
theorem run (nd : (R++C).Nodup) (w : Only (eval s) R C m)
    (window : Window m R S T)
    (room : Space (scope s N low high) p q d a h S T)
    (active : Active (scope s N low high) p q d a h S T T x)
    (answer : go (eval s) S.length (counts (eval s) S T) T=some (xs,k)) :
    ∃ y, Run (scope s N low high) loop x y (S.length*(36*S.length+41)+1) ∧ Done a h xs x y := by
  generalize size : S.length=n at answer ⊢
  induction n using Nat.strongRecOn generalizing S T x h xs k with
  | ind n ih =>
    have r0 := active.r0
    have r1 := active.r1
    cases n with
    | zero =>
      rw [go] at answer
      cases answer
      exact ⟨x,.stop (by omega),fun _ _ _ => rfl,trivial,active.first,active.next,
        by rw [List.length_nil];omega⟩
    | succ n =>
      have alive : ∃ i,i∈S := List.exists_mem_of_length_pos (by omega)
      obtain ⟨i,hi,row,one⟩ := chosenRow nd w window alive
      have col := chosenCol w window hi one
      have hj := col_live window hi
      obtain ⟨cut⟩ := PeelCut.existsCut N low high w window row col
      obtain ⟨z,f,g,o⟩ := PeelRepack.stepRun room active cut
      have count := nextCounts (A:=eval s) (i:=i) window.rows hj
      have sz : (S.erase i).length=n := by rw [List.length_erase_of_mem hi,size];omega
      obtain ⟨ys,l,ans,perm,_⟩ := peel nd w (slide window hi)
      rw [sz] at ans
      simp only [go,row,bind,pure,Option.bind_some,col,count,ans] at answer
      cases answer
      obtain ⟨y,r,v⟩ := ih n (by omega) (slide window hi) (room.advance hi hj) g sz ans
      have yl : ys.length=n := by rw [perm.length_eq,List.length_map,sz]
      have head := room.head
      refine ⟨y,(Run.again (by omega) f r).mono ?_,
        fun _ lo hi => (v.prior _ lo (by omega)).trans (o.prior _ lo hi),
        ⟨(v.prior _ head (by omega)).trans o.row,(v.prior _ (by omega) (by omega)).trans o.col,
          v.data⟩,v.first,by rw [v.next,List.length_cons];omega,by rw [List.length_cons];omega⟩
      rw [size]
      simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
      omega

#print axioms run
end PeelLoop
