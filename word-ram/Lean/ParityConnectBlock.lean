import ParityWitnessPass
import ParityShieldPrice
import ParityConnect

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! In a balanced minor even on one positive cut, all terms meeting the
cut vanish. This avoids assuming the enlarged pivot has a unique matching. -/
namespace ParityConnectBlock
open Lean.Grind ParityBud ParityRank ParityBridge ParityOptimal ParityConverse
  ParityShieldTerm ParityShieldDet
variable {V K F P : Type} [Field F] {M : V → V → F} {A B R C X Y : List V}
  {s : V → Bool}

def keep (s : V → Bool) (M : V → V → F) (i j : V) := if s i = s j then M i j else 0

def Split (s : V → Bool) (A R : List V) :=
  (∀ i ∈ A, s i = true) ∧ (∀ i ∈ R, s i = false)

theorem dotDrop (s : V → Bool) (M : V → V → F) (v : V → F)
    (col : Split s B C) (i : V) :
    dot (keep s M) (B++C) v i = if s i then dot M B v i else dot M C v i := by
  change mv _ _ _ _ = _
  rw [mv_split]
  cases h : s i
  · have a : mv (keep s M) B v i = 0 :=
      zero_lin _ _ (fun x hx => by simp [keep,h,col.1 x hx] <;> grind)
    have b : mv (keep s M) C v i = dot M C v i :=
      congr_lin _ (fun x hx => by simp [keep,h,col.2 x hx])
    rw [a,b]; simp; grind
  · have a : mv (keep s M) C v i = 0 :=
      zero_lin _ _ (fun x hx => by simp [keep,h,col.2 x hx] <;> grind)
    have b : mv (keep s M) B v i = dot M B v i :=
      congr_lin _ (fun x hx => by simp [keep,h,col.1 x hx])
    rw [a,b]; simp; grind

theorem splitFree (row : Split s A R) (col : Split s B C) :
    Free (keep s M) (A++R) (B++C) ↔ Free M A B ∧ Free M R C := by
  classical
  constructor
  · intro h
    have restrict (v : V → F) (hb : ∀ i ∈ A, dot M B v i = 0)
        (hc : ∀ i ∈ R, dot M C v i = 0) :
        ∀ j ∈ B++C, v j = 0 := by
      apply h
      intro i hi
      rw [dotDrop _ _ _ col]
      rcases List.mem_append.mp hi with a|a
      · rw [if_pos (row.1 _ a),hb _ a]
      · rw [row.2 _ a,hc _ a]; rfl
    constructor
    · intro v hv j hj
      let w := fun k => if s k then v k else 0
      have r := restrict w (fun i hi => by
        rw [←hv i hi]; apply congr_lin; intro x hx; simp [w,col.1 x hx])
        (fun i _ => zero_lin _ _ (fun x hx => by simp [w,col.2 x hx] <;> grind))
        j (List.mem_append.mpr (.inl hj))
      simpa [w,col.1 j hj] using r
    · intro v hv j hj
      let w := fun k => if s k then 0 else v k
      have r := restrict w
        (fun i _ => zero_lin _ _ (fun x hx => by simp [w,col.1 x hx] <;> grind))
        (fun i hi => by rw [←hv i hi]; apply congr_lin; intro x hx; simp [w,col.2 x hx])
        j (List.mem_append.mpr (.inr hj))
      simpa [w,col.2 j hj] using r
  · rintro ⟨a,b⟩ v hv j hj
    rcases List.mem_append.mp hj with h|h
    · refine a v ?_ j h
      intro i hi
      have p := hv i (List.mem_append.mpr (.inl hi))
      rwa [dotDrop _ _ _ col,if_pos (row.1 _ hi)] at p
    · refine b v ?_ j h
      intro i hi
      have p := hv i (List.mem_append.mpr (.inr hi))
      simpa only [dotDrop _ _ _ col,row.2 _ hi,Bool.false_eq_true,↓reduceIte] using p

theorem square [DecidableEq V] (row : Split s A R) (col : Split s B C)
    (nd : ((A++R)++(B++C)).Nodup)
    (nz : minor (keep s M) (A++R) (B++C) ≠ 0) : A.length = B.length ∧ R.length = C.length := by
  obtain ⟨m,h⟩ := ParityNonzero.from_minor nd nz
  have v := ParityNonzero.as_match nd h
  obtain ⟨⟨an,rn,_⟩,⟨bn,cn,_⟩,_⟩ := by
    simpa only [List.nodup_append] using nd
  have eq (i) (hi : i ∈ (A++R)++(B++C)) : s i = s (m i) := by
    rcases v.edge i hi with a|a
    · exact Classical.byContradiction fun e => a.2.2 (if_neg e)
    · exact Classical.byContradiction fun e => a.2.2 (if_neg (Ne.symm e))
  have l (i) (hi : i ∈ A++R) : m i ∈ B++C ∧ m (m i) = i ∧ s i = s (m i) :=
    ⟨(h.row i hi).1,(h.row i hi).2.1,eq _ (List.mem_append.mpr (.inl hi))⟩
  have r (i) (hi : i ∈ B++C) : m i ∈ A++R ∧ m (m i) = i ∧ s i = s (m i) :=
    ⟨(h.col i hi).1,(h.col i hi).2,eq _ (List.mem_append.mpr (.inr hi))⟩
  refine ⟨Nat.le_antisymm (ParitySelect.capacity (m:=m) an bn ?_)
    (ParitySelect.capacity (m:=m) bn an ?_),
    Nat.le_antisymm (ParitySelect.capacity (m:=m) rn cn ?_)
      (ParitySelect.capacity (m:=m) cn rn ?_)⟩
  · intro i hi
    obtain ⟨a,b,c⟩ := l i (List.mem_append.mpr (.inl hi))
    exact ⟨(List.mem_append.mp a).resolve_right (fun e => by rw [row.1 i hi,col.2 _ e] at c; contradiction),b⟩
  · intro i hi
    obtain ⟨a,b,c⟩ := r i (List.mem_append.mpr (.inl hi))
    exact ⟨(List.mem_append.mp a).resolve_right (fun e => by rw [col.1 i hi,row.2 _ e] at c; contradiction),b⟩
  · intro i hi
    obtain ⟨a,b,c⟩ := l i (List.mem_append.mpr (.inr hi))
    exact ⟨(List.mem_append.mp a).resolve_left (fun e => by rw [row.2 i hi,col.1 _ e] at c; contradiction),b⟩
  · intro i hi
    obtain ⟨a,b,c⟩ := r i (List.mem_append.mpr (.inr hi))
    exact ⟨(List.mem_append.mp a).resolve_left (fun e => by rw [col.2 i hi,row.1 _ e] at c; contradiction),b⟩

variable [IntModule P] [LE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {S : K → V → Bool} {q : K → P} {cs : List K} {J : K} {a : V → P}

def Priced (M : V → V → F) (X Y : List V) (S : K → V → Bool) (q : K → P)
    (cs : List K) (a : V → P) :=
  ∀ i ∈ X, ∀ j ∈ Y, M i j ≠ 0 → sep S q cs i j ≤ a i + a j

theorem diagonal (nn : ∀ k ∈ cs, 0 ≤ q k) (mem : J ∈ cs) (pos : 0 < q J)
    (ok : Priced M X Y S q cs a)
    (bal : price a (X++Y) = floorCost S q cs (X++Y))
    (even : pop (S J) (X++Y) % 2 = 0) :
    minor M X Y = minor (keep (S J) M) X Y := by
  apply ParityShieldDet.transfer
  intro es h e he
  rcases h with ⟨p,orient,nz⟩|⟨_,_,nz⟩
  · have feas := fun f hf => ok _ (orient f hf).1 _ (orient f hf).2 (nz f hf)
    have cap := (saturated nn bal p feas).2 _ mem pos
    have par := crossing_parity (S J) es
    rw [pop_perm _ p,even] at par
    have eq : S J e.1 = S J e.2 :=
      Classical.byContradiction fun ne => by have := crossed he ne; omega
    exact (if_pos eq).symm
  · by_cases same : S J e.1 = S J e.2
    · exact (if_pos same).symm
    · exact False.elim (nz _ he (if_neg same))

#print axioms dotDrop
#print axioms splitFree
#print axioms square
#print axioms diagonal
end ParityConnectBlock
