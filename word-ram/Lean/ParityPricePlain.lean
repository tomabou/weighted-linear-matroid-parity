import ParityPriceRun
import ParityGrowth

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Dual movement on the whole search up to the first genuine merge.
Sources wrapped on a self-edge continue to move by their cut price.
For each discovered ordinary line the two opposite signs balance. -/
namespace ParityPricePlain
open Lean.Grind ParityCode ParityPrice ParityPad ParityCollision
  ParityDefect ParityGuard ParityDecode ParityBud ParityProgressNext
  ParityProgressSlope ParityShieldPort ParityProgressWitness ParityPriceMotion
  ParityPriceEvent ParityGrowth

variable {F P : Type} (u : Input F P) [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] (sc : Scalars P) {t : ParityInit.Table Nat F}
  {τ : Lex P} {h : Nat → Lex P} {s : State}

def physical (t : ParityInit.Table Nat F) (h : Nat → Lex P) (τ : Lex P) (i : Nat) :=
  h i + depth S (fun _ => τ) (cuts u t) i

def graph (t : ParityInit.Table Nat F) (h : Nat → Lex P) (τ : Lex P) :
    ParityBR.Graph Nat where
  edge i j := ParityNonzero.edge t.M t.B t.N i j ∧
    sep S (fun _ => τ) (cuts u t) i j = physical u t h τ i + physical u t h τ j
  pos c := ∃ k ∈ cuts u t, 0 < τ ∧ c = (fun i => S k i = true)

def DF (u : Input F P) (t : ParityInit.Table Nat F) (h : Nat → Lex P) (τ : Lex P) :=
  ∀ i j, t.M i j ≠ 0 →
    sep S (fun _ => τ) (cuts u t) i j ≤ physical u t h τ i + physical u t h τ j

def moved (u : Input F P) (t : ParityInit.Table Nat F) (h : Nat → Lex P)
    (s : State) (δ : Lex P) := (ParityGuard.advance (frame u t.B h s) δ).h

omit [LE P] [DecidableLE P] in
theorem depth_value (t : ParityInit.Table Nat F) (h : Nat → Lex P) (τ : Lex P) (i : Nat) :
    physical u t h τ i = h i + if i/2 ∈ cuts u t then τ else 0 := by
  rw [physical,depth_eq _ (nodup u t)]

omit [LE P] [DecidableLE P] in
theorem normalise (t : ParityInit.Table Nat F) (h : Nat → Lex P) (τ : Lex P) (i : Nat) :
    height S (cuts u t) (physical u t h τ) (fun _ => τ) i = h i := by
  rw [height,physical]; grind

omit [DecidableLE P] in
theorem crossing {i j : Nat} (ne : i/2 ≠ j/2) :
    (graph u t h τ).edge i j ↔ ParityNonzero.edge t.M t.B t.N i j ∧ h i+h j=0 := by
  change (_ ∧ sep _ _ _ _ _ = _) ↔ _
  rw [ParityProgressNext.separate (by
    intro k _ x
    simp [S] at x ⊢
    exact fun h => ne (x.trans h.symm))]
  rw [physical,physical]
  grind

omit [IntModule P] [LE P] [DecidableLE P] [Field F] [DecidableEq F] in
theorem splitPlus (B : List Nat) (h : Nat → Lex P) (s : State) (i : Nat)
    (active : ParityPriceDigits.role u B i = .plus) :
    (frame u B h s).role i = .plus := by
  obtain ⟨lt,src⟩ := (ParityPriceDigits.active u).mp active
  exact (plus u B h s i).mpr ⟨List.mem_range.mpr lt,.inl src⟩

omit [LE P] [DecidableLE P] in
theorem fixed (t : ParityInit.Table Nat F) (h : Nat → Lex P) (s : State)
    (τ δ : Lex P) (i : Nat) (k : i/2 ∈ cuts u t) :
    physical u t (moved u t h s δ) (τ+δ) i = physical u t h τ i := by
  have g := splitPlus u t.B h s i ((ParityPriceDigits.active u).mpr (enabled u t _ k))
  rw [depth_value,depth_value,if_pos k,if_pos k]
  unfold moved ParityGuard.advance
  simp only [move,frame] at *
  grind

omit [DecidableLE P] in
theorem motion (law : Law u t.B h (graph u t h τ) s) (δ : Lex P) :
    Motion (lines u) t.B S [] (cuts u t) [] pair (physical u t h τ)
      (physical u t (moved u t h s δ) (τ+δ)) (fun _ => τ) (fun _ => τ+δ) δ where
  real := by intro k _ e he; rw [S,S,ParityPriceMotion.real u he]
  unique := .nil
  dummy := by simp
  outside := by simp
  normal := by simp
  sparse := by intro k _; exact sparse u t.B k
  separate := by intro e _ _; exact ParityPriceMotion.separate _ (nodup u t) _
  df3 := by simp
  df3' := by simp
  held := by simp
  raise := by intros; rfl
  pair := by
    intro e he zero
    obtain ⟨k,hk,rfl⟩ := ParityPriceDigits.paired u _ he
    have l : 2*k/2 = k := by omega
    have r : (2*k+1)/2 = k := by omega
    have mem : k ∈ ids u := List.mem_range.mpr hk
    have no : source t.B k = false := zero
    have off : k ∉ cuts u t := fun m => Bool.false_ne_true (zero.symm.trans (enabled u t k m).2)
    simp only [pair,depth_value,l,r,if_neg off,moved,ParityGuard.advance,frame,if_pos mem,no,
      Bool.false_eq_true,↓reduceIte]
    cases e : s.parent k with
    | none => simp [move]
    | some v =>
      have g := (law.ok k v e).2.2.1
      rcases (show 2*k = s.gate k ∨ 2*k+1 = s.gate k by omega) with a|a
      · simp [move,a]; grind
      · simp [move,a,show 2*k ≠ s.gate k by omega]; grind
  source := by
    intro e he one i hi
    have eq : i/2=e.1/2 := hi.elim (fun t => t ▸ rfl)
      (fun t => t.symm ▸ (ParityPriceMotion.real u he).symm)
    have g := splitPlus u t.B h s i (by rw [roles u t.B he _ hi,if_pos one])
    by_cases m : i/2 ∈ cuts u t
    · rw [fixed _ _ _ _ _ _ _ m,if_neg (by rw [missing,←eq]; exact fun x => x m)]
    · rw [if_pos ((missing _ _).mpr (by rwa [←eq])),depth_value,depth_value,if_neg m,if_neg m]
      change move ((frame u t.B h s).role i) (h i) δ + 0 = _
      rw [g,move]; grind

theorem internal (v : Valid u sc t) (i j : Nat) (nz : t.M i j ≠ 0)
    (eq : i/2=j/2) : i/2 ∈ cuts u t := by
  obtain ⟨hi,hj,ne⟩ := ParityPriceEvent.split u sc v _ _ nz
  apply self u t i j nz ne eq
  apply (ParityPriceDigits.active u).mpr
  have p := v.part.mem_iff.mpr (List.mem_append_left _ hi)
  refine ⟨ParityPriceDigits.axis u i p,?_⟩
  rcases (show (2*(i/2)=i ∧ 2*(i/2)+1=j) ∨ (2*(i/2)=j ∧ 2*(i/2)+1=i) by omega)
    with ⟨a,b⟩|⟨a,b⟩
  · rw [show pair (i/2)=(i,j) from Prod.ext a b]; simp [single,hi,hj]
  · rw [show pair (i/2)=(j,i) from Prod.ext a b]; simp [single,hi,hj]

omit [LE P] [DecidableLE P] in
theorem boundary {i j : Nat} (ne : i/2 ≠ j/2) :
    sep S (fun _ => τ) (cuts u t) i j = physical u t h τ i + physical u t h τ j ↔
      h i + h j = 0 := by
  rw [ParityProgressNext.separate (by
    intro k _ x
    simp [S] at x ⊢
    exact fun h => ne (x.trans h.symm))]
  rw [physical,physical]
  grind

def dual (nn : 0 ≤ τ) (df : DF u t h τ) :
    ParityTight.Dual (graph u t h τ) (ParityNonzero.edge t.M t.B t.N) Nat (Lex P) where
  h := physical u t h τ
  S := S
  q := fun _ => τ
  cs := cuts u t
  nonneg _ _ := nn
  feasible := by
    rintro i j (⟨_,_,nz⟩|⟨_,_,nz⟩)
    · exact df _ _ nz
    · rw [ParityTight.sep_symm,AddCommMonoid.add_comm]
      exact df _ _ nz
  edge := fun _ _ => Iff.rfl
  pos := fun _ => Iff.rfl

omit [DecidableLE P] in
theorem balanced (law : Law u t.B h (graph u t h τ) s) (δ : Lex P) (k : Nat)
    (hk : k ∈ ids u) (z : source t.B k = false) :
    moved u t h s δ (2*k) + moved u t h s δ (2*k+1) = h (2*k) + h (2*k+1) := by
  have he : pair k ∈ lines u := by rw [ParityGrowth.padded]; exact List.mem_map_of_mem hk
  have a := (motion u law δ).pair _ he z
  have off : k ∉ cuts u t := fun m => Bool.false_ne_true (z.symm.trans (enabled u t k m).2)
  simp only [pair,depth_value,show 2*k/2=k by omega,show (2*k+1)/2=k by omega,if_neg off] at a
  grind

variable [Std.IsLinearOrder P] [OrderedAdd P]

def ray (v : Valid u sc t) (nn : 0 ≤ τ) (df : DF u t h τ)
    (law : Law u t.B h (graph u t h τ) s) :
    Ray (lines u) t.B S pair [] (cuts u t) [] (frame u t.B h s) (physical u t h τ)
      (fun _ => τ) [] (frame u t.B h s).role t.M where
  vert δ := physical u t (moved u t h s δ) (τ+δ)
  cut δ _ := τ+δ
  motion := fun δ _ => motion u law δ
  nonneg := fun _ _ => nn
  positive := by simp
  prices := by intros; left; grind
  speed := by
    intro δ _ i
    rw [List.nil_append,List.append_nil,normalise]
    rfl
  contact := by intros; exact ⟨rfl,rfl⟩
  localDF := by intro i j nz _; rw [List.nil_append,List.append_nil]; exact df _ _ nz
  internal := by
    intro δ _ i j nz inn
    have eq : i/2=j/2 := Classical.byContradiction inn
    have k := internal u sc v _ _ nz eq
    rw [fixed _ _ _ _ _ _ _ k,fixed _ _ _ _ _ _ j (eq ▸ k),
      internal_sep _ _ _ _ eq,internal_sep _ _ _ _ eq]

omit [DecidableLE P] [OrderedAdd P] [Std.IsLinearOrder P] in
theorem retained (law : Law u t.B h (graph u t h τ) s) (δ : Lex P) :
    Law u t.B (moved u t h s δ) (graph u t (moved u t h s δ) (τ+δ)) s where
  ok := by
    intro k r p
    obtain ⟨hk,z,g,e,sr,d⟩ := law.ok _ _ p
    refine ⟨hk,z,g,?_,sr,d⟩
    have ne : r/2 ≠ s.gate k/2 := by
      intro eq; rw [g] at eq; rw [eq] at d; omega
    obtain ⟨edge,q⟩ := (crossing u ne).mp e
    refine (crossing u ne).mpr ⟨edge,?_⟩
    have m : (frame u t.B h s).role (s.gate k) = .minus := by simp [frame,g,hk,z,p]
    change move ((frame u t.B h s).role r) (h r) δ +
      move ((frame u t.B h s).role (s.gate k)) (h (s.gate k)) δ = 0
    rw [sr,m,move,move]; grind

theorem advance (even : u.m % 2 = 0) (pos : 0 < defect t.B (lines u))
    (v : Valid u sc t) (nn : 0 ≤ τ) (df : DF u t h τ)
    (law : Law u t.B h (graph u t h τ) s) (closed : Closed (frame u t.B h s) t.M) :
    ∃ δ : Lex P, 0 < δ ∧ First (frame u t.B h s) (limit []) t.M (δ+δ) ∧
      let h' := moved u t h s δ
      DF u t h' (τ+δ) ∧ Law u t.B h' (graph u t h' (τ+δ)) s ∧
        ¬ Closed (frame u t.B h' s) t.M := by
  let r := ray u sc v nn df law
  have n : (t.B++t.N++ends (([]:List Nat).map pair)).Nodup := by
    simpa [ends] using v.part.nodup_iff.mp (nd u)
  have fe : ParityGuard.Feasible (frame u t.B h s) t.M := by
    intro i j ne nz
    have a := df i j nz
    rw [ParityProgressNext.separate (by
      intro k _ x
      simp [S] at x ⊢
      exact fun f => ne (x.trans f.symm)),physical,physical] at a
    change 0 ≤ h i + h j
    grind
  have eps : 0 < (scalars sc).unitW := by have := (scalars sc).positive; grind
  obtain ⟨δ,hd,f⟩ := ParityProgressNext.first r v.part n v.basis pos
    (disjoint u) (padded u even) v.rep fe closed v.panel _ eps
    (fun x => ⟨_,halves sc x⟩)
  refine ⟨δ,hd,f,?_,retained u law δ,update_opens f.1 (by simp [limit])⟩
  have b := (legal r fe closed hd f.2).2
  simp only [List.nil_append,List.append_nil] at b
  exact b

#print axioms depth_value
#print axioms normalise
#print axioms crossing
#print axioms splitPlus
#print axioms fixed
#print axioms motion
#print axioms internal
#print axioms boundary
#print axioms balanced
#print axioms retained
#print axioms advance
end ParityPricePlain
