import PortWeighted
import ForestOneline

/-! Direct radix-32 recovery on the physical restart after the
first augmentation. Launch lines have indices beyond the original
padded problem; the old count would silently discard these digits. -/
namespace PortLaunch
open Lean.Grind ParityCode ParityPrice ParityGrowth
  SinglePortStart PortController PortPivot PortEvent PortChart
  ForestLine.Executable
open ParityPriceDigits (count)
open ParityPriceRead (Enc)

variable {F P : Type} [Field F] [DecidableEq F]
  [IntModule P] [LE P] [DecidableLE P] (D : Job F P) {i j r : Nat}

def current := cutFreeSearch D.u D.sc D.x D.d
def B := (phase2 D.u D.d).B
def stamp := clock D.sc D.u D.x D.d

theorem actual (h : (current D).role i = .plus) :
    ∃ r, r < D.u.m ∧ root D.u r ∈ residual D.u D.d ∧
      (i = root D.u r ∨ i = root D.u r + 1) := by
  obtain ⟨j,m,loc⟩ := (source_exact D.even i).mp h
  obtain ⟨r,b,e⟩ := List.mem_map.mp (residual_sub D.u D.d m)
  have : r=j := by unfold root at e; omega
  subst r
  exact ⟨j,List.mem_range.mp b,m,loc⟩

theorem index (h : (current D).role i = .plus) :
    i/2 < grand D.u ∧ source (B D) (i/2) = true := by
  obtain ⟨r,m,live,loc⟩ := actual D h
  have mem : root D.u r ∈ B D := by
    rw [B,target_B D.even D.offer]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ live)
  have neg : root D.u r + 1 ∉ B D := (launch_member D.even D.offer m).2
  have e := launchIndex D.u D.even r
  refine ⟨by unfold grand; omega,?_⟩
  unfold source
  rw [show pair (i/2) = (root D.u r,root D.u r+1) by unfold pair; congr 1 <;> omega]
  simp [ParityDefect.single,mem,neg]

theorem sourceCode (h : (current D).role i = .plus) :
    ParityRoute.code (ForestPlain.piece (B D) i) (List.range (grand D.u)) =
      sign (B D) i * 32^(i/2) := by
  obtain ⟨n,e⟩ := index D h
  rw [ForestPlain.piece,ite_eq_left e,List.range_eq_range']
  simpa only [Nat.zero_add,ParityGrowth.digit] using! ParityPriceDigits.digit _ _ 0 (sign (B D) i) n

theorem priceMark (h : (current D).role i = .plus) :
    (current D).h i - -(stamp D) =
      if i ∈ B D then -pairPrice D.x (i/2) else pairPrice D.x (i/2) := by
  obtain ⟨r,m,live,loc⟩ := actual D h
  have mem : root D.u r ∈ B D := by
    rw [B,target_B D.even D.offer]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ live)
  have neg : root D.u r + 1 ∉ B D := (launch_member D.even D.offer m).2
  have e := launchIndex D.u D.even r
  change (if i ∈ B D then -atPrice D.u D.x (stamp D) i else atPrice D.u D.x (stamp D) i) - _ = _
  rcases loc with h|h
  · rw [h,ite_eq_left mem,ite_eq_left mem,atRoot D.even,rootCost,show root D.u r/2=count D.u+r by omega]
    grind
  rw [h,ite_eq_right neg,ite_eq_right neg,atPrice]
  rw [ite_eq_right (show ¬ (root D.u r + 1)/2 < count D.u by omega),
    ite_eq_right (show ¬(root D.u r+1)%2=0 by omega)]
  grind

theorem taggedPair (m : j < grand D.u) :
    ((pairPrice D.x j)+(pairPrice D.x j)).aux = tag D.sc j := by
  change D.x.value (slot j + 1) + D.x.value (slot j + 1) = _
  rw [(D.stamped j m).2,D.sc.halves]

theorem code (h : (current D).role i = .plus) :
    Enc D.sc ((current D).h i - -(stamp D))
      (ParityRoute.code (ForestPlain.piece (B D) i) (List.range (grand D.u))) := by
  have m := taggedPair D (index D h).1
  rw [priceMark D h,sourceCode D h]
  unfold Enc
  rw [sign,IntModule.mul_zsmul]
  split
  · change -(pairPrice D.x (i/2)).aux + -(pairPrice D.x (i/2)).aux = (-1 : Int) • tag D.sc (i/2)
    change (pairPrice D.x (i/2)).aux + (pairPrice D.x (i/2)).aux = _ at m
    grind
  rw [IntModule.one_zsmul]
  exact m

#print axioms actual
#print axioms index
#print axioms sourceCode
#print axioms priceMark
#print axioms taggedPair
#print axioms code

end PortLaunch
