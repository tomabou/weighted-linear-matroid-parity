import PortEventSpec
import ParityProgressNext
import ParityInvariantPrice

/-! Connect the executable undoubled gap to v0.3's doubled ParityGuard event and actual price motion. -/
namespace PortEvent
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

open ParityDefect
variable {F P : Type} {u : Input F P} {x : Ctrl F P} {i j : Nat} {e : Nat × Nat}

def roles (u : Input F P) (j : Nat) : ParityGuard.Role :=
  if u.n + u.m ≤ j ∧ j < span u then .plus else .idle

theorem lowNotRoot (hi : i < u.n+u.m) : i ∉ roots u := by
  intro h
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
  unfold root at hi
  omega

theorem inputIdle (even : u.m%2=0) (he : e ∈ ordinary u) :
    single (roots u) e = false ∧ roles u e.1 = .idle ∧ roles u e.2 = .idle := by
  have l := ParityNo.fst_mem_ends _ _ he
  have r : e.2 ∈ ends (ordinary u) := ParityTight.ends_iff.mpr ⟨e,he,.inr rfl⟩
  rw [ordinaryLabels u even,List.mem_range] at l r
  simp [single,lowNotRoot l,lowNotRoot r,roles,Nat.not_le.mpr l,Nat.not_le.mpr r]

theorem unitPlus (he : e ∈ units u) :
    single (roots u) e = true ∧ roles u e.1 = .plus ∧ roles u e.2 = .plus := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
  have hi' := List.mem_range.mp hi
  have left : root u i ∈ roots u := List.mem_map.mpr ⟨i,hi,rfl⟩
  have right : root u i + 1 ∉ roots u := by
    intro h
    obtain ⟨a,_,eq⟩ := List.mem_map.mp h
    unfold root at eq
    omega
  refine ⟨by simp [single,left,right],?_,?_⟩ <;> unfold roles <;>
    rw [ite_eq_left (by simp only [root,span];omega)]

theorem initialDefect (u : Input F P) (even : u.m%2=0) :
    defect (roots u) (ordinary u ++ units u) = u.m := by
  have l : (ordinary u).filter (single (roots u)) = [] := List.filter_eq_nil_iff.mpr
    (fun _ h => by simp [(inputIdle even h).1])
  have r : (units u).filter (single (roots u)) = units u := List.filter_eq_self.mpr
    (fun _ h => (unitPlus h).1)
  rw [defect,List.filter_append,l,r,List.nil_append]
  simp [units]

variable [IntModule P]

def before (u : Input F P) (x : Ctrl F P) : ParityGuard.Frame Nat Nat (Lex P) :=
  ⟨fun j => j/2,fun j => decide (j ∈ roots u),roles u,
   ParityDecode.signed (roots u) (stored x)⟩

def shifted (u : Input F P) (x : Ctrl F P) :=
  ParityGuard.advance (before u x) (best x)

theorem motion (even : u.m%2=0) :
    ParityProgressSlope.Motion (ordinary u ++ units u) (roots u) (fun _ _ => false)
      [] [] [] pair (before u x).h (shifted u x).h (fun _ => 0) (fun _ => 0) (best x) := by
  refine ⟨by simp,by simp,by simp,by simp,by simp,by simp,by simp,by simp,by simp,by simp,by simp,?_,?_⟩
  · intro e he hs
    rcases List.mem_append.mp he with l|r
    · obtain ⟨_,a,b⟩ := inputIdle even l
      simp only [shifted,ParityGuard.advance,before,a,b,ParityGuard.move]
    · exact False.elim (Bool.false_ne_true (hs.symm.trans (unitPlus r).1))
  · intro e he hs v hv
    rcases List.mem_append.mp he with l|r
    · exact False.elim (Bool.false_ne_true ((inputIdle even l).1.symm.trans hs))
    · obtain ⟨_,a,b⟩ := unitPlus r
      rcases hv with rfl|rfl <;> simp [shifted,ParityGuard.advance,before,a,b,ParityGuard.move]

theorem preserved (even : u.m%2=0) (he : e ∈ ordinary u ++ units u) :
    ParityInvariantPrice.amount (roots u) (shifted u x).h e =
      ParityInvariantPrice.amount (roots u) (before u x).h e :=
  ParityInvariantPrice.motion (motion even) he

variable [Field F] [LE P] [DecidableLE P] {sc : Scalars P}

theorem amount (start : Begin sc u x) (even : u.m%2=0) (he : e ∈ ordinary u ++ units u) :
    ParityInvariantPrice.amount (roots u) (shifted u x).h e = tagged sc u e := by
  have amountAt (i : Nat) (hi : i ∈ ends (ordinary u ++ units u)) :
      ParityPivotDual.col (roots u) (before u x).h i =
        ParityDecode.cost (tagged sc u) (ParityPrice.half sc) i := by
    rw [fullLabels u even,List.mem_range] at hi
    rw [← valueOf sc start.prices even hi]
    simp only [ParityPivotDual.col,before,ParityDecode.signed]
    split <;> grind
  rw [preserved even he,ParityInvariantPrice.amount,amountAt _ (ParityTight.ends_iff.mpr ⟨_,he,.inl rfl⟩),
    amountAt _ (ParityTight.ends_iff.mpr ⟨_,he,.inr rfl⟩)]
  have eq : ∃ i, e = pair i := by
    rcases List.mem_append.mp he with h|h
    · obtain ⟨i,_,rfl⟩ := ParityPriceDigits.paired u _ h
      exact ⟨_,rfl⟩
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      rw [launchIndex u even]
      exact ⟨_,rfl⟩
  obtain ⟨k,rfl⟩ := eq
  simp only [ParityDecode.cost,pair,show 2*k/2=k by omega,show (2*k+1)/2=k by omega]
  exact ParityPrice.halves _ _

theorem shape (start : Begin sc u x) (even : u.m%2=0) (nz : (table u x).M i j ≠ 0) :
    i ∈ roots u ∧ u.n+u.m ≤ i ∧ i < span u ∧ j < u.n+u.m := by
  obtain ⟨row,col⟩ := start.ready.panel _ _ nz
  change i ∈ roots u at row
  change j ∈ nonbasis u at col
  refine ⟨row,?_⟩
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp row
  have hi := List.mem_range.mp ha
  have rr : root u a ∈ roots u := List.mem_map.mpr ⟨_,ha,rfl⟩
  refine ⟨by unfold root;omega,by unfold root span;omega,?_⟩
  apply Classical.byContradiction
  intro ge
  apply nz
  have fill : Fill u x.field u.m 0 := start.mem.data
  change ParityPeelMixed.pad _ _ _ _ _ = _
  rw [ParityPeelMixed.pad,ite_eq_left ⟨rr,col⟩,reindex,
    show (root u a-(u.n+u.m))/2=a by unfold root;omega,
    fill.done hi (names u even j col).1,matrix,ite_eq_left hi,ite_eq_right (by omega),ite_eq_right (by omega)]

theorem point (start : Begin sc u x) (even : u.m%2=0) (nz : (table u x).M i j ≠ 0) :
    ParityGuard.Outside (before u x) i j ∧
    (before u x).role i = .plus ∧ (before u x).role j = .idle ∧
    (before u x).h i + (before u x).h j = stored x j - stored x i := by
  obtain ⟨r,h₁,h₂,h₃⟩ := shape start even nz
  refine ⟨?_,ite_eq_left ⟨h₁,h₂⟩,ite_eq_right (by omega),?_⟩
  · change i/2 ≠ j/2
    have := bounds even
    omega
  · simp only [before,ParityDecode.signed,ite_eq_left r,ite_eq_right (lowNotRoot h₃)]
    grind

variable [Std.IsLinearOrder P] [OrderedAdd P]

omit [OrderedAdd P] in
theorem candidateAt (start : Begin sc u x) (even : u.m%2=0)
    (event : First u x (best x)) (nz : (table u x).M i j ≠ 0) :
    ParityGuard.Candidate (before u x) i j ∧
      ParityGuard.deadline (before u x) i j = (stored x j - stored x i) + (stored x j - stored x i) := by
  obtain ⟨off,r,c,price⟩ := point start even nz
  refine ⟨⟨off,?_,.inr (.inl ⟨r,c⟩)⟩,?_⟩
  · rw [price]
    have hp := event.1
    have low := event.2.2 i j nz
    grind
  · simp only [ParityGuard.deadline,price,r,c,reduceCtorEq,and_false,↓reduceIte]

def noCaps : Lex P → Prop := ParityProgressNext.limit []

theorem firstGuard (start : Begin sc u x) (even : u.m%2=0) (event : First u x (best x)) :
    ParityGuard.First (before u x) noCaps (table u x).M (best x+best x) := by
  obtain ⟨r,s,nz,attain⟩ := event.2.1
  obtain ⟨c,h⟩ := candidateAt start even event nz
  refine ⟨.inr ⟨_,_,c,by rw [attain]; exact h,nz⟩,?_⟩
  intro d fire
  obtain ⟨a,b,_,rfl,nz'⟩ := fire.resolve_left (by simp [noCaps,ParityProgressNext.limit])
  rw [(candidateAt start even event nz').2]
  have := event.2.2 _ _ nz'
  grind

structure Dual (u : Input F P) (x : Ctrl F P) : Prop where
  first : First u x (best x)
  timed : ParityGuard.First (before u x) noCaps (table u x).M (best x+best x)
  initial : ParityGuard.Feasible (before u x) (table u x).M
  closed : ParityGuard.Closed (before u x) (table u x).M
  current : ParityGuard.Feasible (shifted u x) (table u x).M
  openNow : ¬ ParityGuard.Closed (shifted u x) (table u x).M

theorem dual (start : Begin sc u x) (even : u.m%2=0) (event : First u x (best x)) :
    Dual u x := by
  have timed := firstGuard start even event
  have initial : ParityGuard.Feasible (before u x) (table u x).M :=
    fun _ _ _ nz => (candidateAt start even event nz).1.2.1.1
  have closed : ParityGuard.Closed (before u x) (table u x).M := by
    intro i j _ _ eq
    apply Classical.byContradiction
    intro nz
    have := (candidateAt start even event nz).1.2.1
    grind
  exact ⟨event,timed,initial,closed,ParityGuard.update_feasible initial closed event.1 timed,
    ParityGuard.update_opens timed.1 (by simp [noCaps,ParityProgressNext.limit])⟩

#print axioms motion
#print axioms amount
#print axioms dual
end PortEvent
