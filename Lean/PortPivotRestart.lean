import PortPivotDefect
import ParityNonzero

/-! Cut-free external state after the actual first weighted exchange.
The price map remains the one computed at the event, not a fresh
initialization at half-weights. Dark launch mates stay absent from
support, so active sources cannot have a mutual support edge. -/
set_option linter.deprecated false

namespace PortPivot
open Lean.Grind ParityCode ParityMachine ParityRectRun ParityInit
open PortEvent PortController SinglePortStart ParityPad ParityBud
open ParityPrice (Lex)

variable {F P : Type} [Field F] [DecidableEq F]
  {u : Input F P} {x : Ctrl F P} {d : Bid}

theorem zero_col_pivot {t : Table Nat F} {i j z : Nat} (nz : z≠i)
    (zero : ∀ k, t.M k z=0) : ∀ k, (pivot t i j).M k z=0 := by
  intro k
  by_cases h : (pivot t i j).M k z=0
  · exact h
  · obtain ⟨a,b⟩ := pivot_panel h
    rw [pivot_at a b,exchange,ratio,prior,if_neg nz,zero]
    split <;> grind [prior]

theorem stage_passive (even : u.m%2=0) (j : Nat) :
    ∀ i, (stage u).M i (root u j+1) = 0 := by
  intro i
  unfold stage
  dsimp
  unfold ParityPeelMixed.pad
  split
  · exact norm_passive even _ _
  · rfl

theorem phase2_passive (even : u.m%2=0) (j : Nat) :
    ∀ i, (phase2 u d).M i (root u j+1) = 0 := by
  apply zero_col_pivot (by unfold root; omega)
  apply zero_col_pivot (by unfold root; omega)
  exact stage_passive even j

def RestartSource (u : Input F P) (d : Bid) (i : Nat) :=
  ∃ k, root u k ∈ residual u d ∧ (i=root u k ∨ i=root u k+1)

variable [IntModule P] [LE P] [DecidableLE P]
  [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] {sc : Scalars P}

theorem independent_sources (even : u.m%2=0) (win : Winner u x d)
    (p : Written sc u x (grand u))
    {i j : Nat} (hi : RestartSource u d i) (hj : RestartSource u d j) :
    ¬ ParityNonzero.edge (phase2 u d).M (phase2 u d).B (phase2 u d).N i j := by
  have v := phase2_valid win p even
  have l : ((phase2 u d).B++(phase2 u d).N).Nodup := v.part.nodup_iff.mp
    (by rw [fullLabels u even]; exact List.nodup_range)
  have dis := (List.nodup_append.mp l).2.2
  have dark (v : Nat) (h : RestartSource u d v) :
      v ∈ (phase2 u d).B ∨ ∀ i, (phase2 u d).M i v=0 := by
    obtain ⟨k,m,f|f⟩ := h
    · left; rw [f,target_B even win.offer]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)
    · right; rw [f]; exact phase2_passive even k
  rintro (⟨ib,jn,ij⟩ | ⟨jb,in',ji⟩)
  · rcases dark j hj with bj|zero
    · exact dis _ bj _ jn rfl
    · exact ij (zero i)
  · rcases dark i hi with bi|zero
    · exact dis _ bi _ in' rfl
    · exact ji (zero j)

def resumeH (u : Input F P) (sc : Scalars P) (x : Ctrl F P) (d : Bid) (i : Nat) :=
  if i ∈ (phase2 u d).B then -atPrice u x (clock sc u x d) i else atPrice u x (clock sc u x d) i

def resumeGraph (u : Input F P) (sc : Scalars P) (x : Ctrl F P) (d : Bid) :=
  ParityTight.plain (fun i j => ParityNonzero.edge (phase2 u d).M (phase2 u d).B
    (phase2 u d).N i j ∧ 0=resumeH u sc x d i + resumeH u sc x d j)

def resumeDual (win : Winner u x d) (p : Written sc u x (grand u)) (even : u.m%2=0) :
    ParityTight.Dual (resumeGraph u sc x d)
      (ParityNonzero.edge (phase2 u d).M (phase2 u d).B (phase2 u d).N) Nat (Lex P) where
  h := resumeH u sc x d
  S := fun _ _ => false
  q := fun _ => 0
  cs := []
  nonneg := by simp
  feasible := by
    have v := phase2_valid win p even
    have l : ((phase2 u d).B++(phase2 u d).N).Nodup := v.part.nodup_iff.mp
      (by rw [fullLabels u even]; exact List.nodup_range)
    have dis := (List.nodup_append.mp l).2.2
    intro i j e
    change 0 ≤ resumeH u sc x d i + resumeH u sc x d j
    rcases e with ⟨ib,jn,ij⟩|⟨jb,in',ji⟩
    · rw [resumeH,if_pos ib,resumeH,if_neg (fun h => dis _ h _ jn rfl)]
      have le := v.df2 _ _ ij
      grind
    · rw [resumeH,if_neg (fun h => dis _ h _ in' rfl),resumeH,if_pos jb]
      have le := v.df2 _ _ ji
      grind
  edge := fun i j => by rfl
  pos := by intro i; simp [resumeGraph,ParityTight.plain]

def cutFreeSearch (u : Input F P) (sc : Scalars P) (x : Ctrl F P) (d : Bid) :
    ParityGuard.Frame Nat Nat (Lex P) where
  block i := i/2
  pos i := decide (i ∈ (phase2 u d).B)
  h := resumeH u sc x d
  role i := if (residual u d).any (fun k => k/2 == i/2) then .plus else .idle

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem source_exact (even : u.m%2=0) (i : Nat) :
    (cutFreeSearch u (sc:=sc) x d).role i = .plus ↔ RestartSource u d i := by
  simp only [cutFreeSearch,RestartSource]
  rw [show (if (residual u d).any (fun k => k/2 == i/2) then
    ParityGuard.Role.plus else ParityGuard.Role.idle) = .plus ↔
      (residual u d).any (fun k => k/2 == i/2) = true by split <;> simp_all]
  rw [List.any_eq_true]
  constructor
  · rintro ⟨k,h,e⟩
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp (residual_sub u d h)
    have evenRoot := launchIndex u even r
    have eq := beq_iff_eq.mp e
    exact ⟨r,h,by omega⟩
  · rintro ⟨k,h,f|f⟩
    · exact ⟨_,h,by rw [f]; simp⟩
    · refine ⟨_,h,beq_iff_eq.mpr ?_⟩
      have evenRoot := launchIndex u even k
      omega

theorem restart_sound (even : u.m%2=0) (win : Winner u x d)
    (p : Written sc u x (grand u)) :
    (∀ e ∈ ordinary u ++ units u, atPrice u x (clock sc u x d) e.1 +
      atPrice u x (clock sc u x d) e.2 = tagged sc u e) ∧
    ParityDefect.defect (phase2 u d).B (ordinary u ++ units u) + 2 = u.m ∧
    ∀ i j, (cutFreeSearch u sc x d).role i = .plus →
      (cutFreeSearch u sc x d).role j = .plus → ¬ (resumeGraph u sc x d).edge i j := by
  exact ⟨conserved even p _,defect_exact even win.offer,fun i j a b h =>
    independent_sources even win p ((source_exact even i).mp a)
      ((source_exact even j).mp b) h.1⟩

#print axioms source_exact
#print axioms restart_sound
#print axioms phase2_passive
#print axioms independent_sources
#print axioms resumeDual
end PortPivot
