import WordBootAuxCPU

/-! Constant-time ordered comparison for the first-pivot scan, including
the primary word and the exact symbolic auxiliary tie-break. -/
namespace WordBootPrimaryCPU
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary ParityCode
open WordBootAuxCPU (atPC)

local instance (i j k l : Nat) : Decidable (WordBootRank.auxOrder i j k l) :=
  inferInstanceAs (Decidable (k<i ∨ i=k ∧ j≤l))

def diff (x y : Reg) : Expr :=
  .add (.reg x) (.mul (.reg .scale) (.reg y))

def code (p yes no : Nat) : List Code :=
  [ .branch (diff .old .seen) (.reg .outer) yes,
    .branch (diff .seen .old) (.reg .outer) no ] ++
      WordBootAuxCPU.code (p+2) yes no

structure Placed (pr : List Code) (p yes no : Nat) : Prop where
  atCode : ∀ j<8, pr.getD (p+j) (.ordinary .abort) = (code p yes no).getD j (.ordinary .abort)

theorem Placed.aux {pr : List Code} {p yes no : Nat} (h : Placed pr p yes no) :
    WordBootAuxCPU.Placed pr (p+2) yes no := by
  constructor
  intro j hj
  have e := h.atCode (2+j) (by omega)
  rw [←Nat.add_assoc] at e
  rw [e]
  unfold code
  rw [Nat.add_comm 2 j]
  rfl

variable {b f : Nat} {F : Type} [Field F] [DecidableEq F]
    {C : Codec F f} {I : InputROM b f} {σ : State b f} {H : File b}
    {pr : List Code} {p yes no : Nat}

theorem diff_eval (bank : Mem b) (ρ : Env b) (x y : Reg)
    (minus : (ρ .scale).val = -1) (room : Fits b ((ρ x).val - (ρ y).val)) :
    Eval bank ρ (diff x y) ((ρ x).val-(ρ y).val) 5 := by
  have minusFits : Fits b (-(ρ y).val) := by
    have e := (ρ y).property
    simpa only [Fits,Int.natAbs_neg] using e
  have mul : Eval bank ρ (.mul (.reg .scale) (.reg y)) (-(ρ y).val) 3 := by
    have eq : (ρ .scale).val * (ρ y).val = -(ρ y).val := by rw [minus,Int.neg_one_mul]
    rw [←eq]
    exact .mul (.reg _) (.reg _) (by rwa [eq])
  rw [Int.sub_eq_add_neg] at room ⊢
  exact .add (.reg _) mul room

theorem branch_at {pc target : Nat} {a : Expr} {v : Int}
    (room : Small b pc) (codeAt : pr.getD pc (.ordinary .abort) = .branch a (.reg .outer) target)
    (ev : Eval H.main H.env a v 5) (one : (H.env .outer).val = 1) :
    Tick C I pr (atPC σ H pc) (.step (atPC σ H (if v<0 then target else pc+1))) 10 := by
  have o : Eval H.aux H.env (.reg .outer) 1 1 := by rw [←one]; exact .reg _
  have t : Tick C I pr (atPC σ H pc)
      (chosen (go σ pc) H v 1 target) 10 := by
    unfold Tick Native.fetch atPC
    change Do C I (go σ pc) H (pr.getD (idx b pc).val _) _ _
    rw [idx_eq room,codeAt]
    exact .branch ev o
  have out : chosen (go σ pc) H v 1 target =
      .step (atPC σ H (if v<0 then target else pc+1)) := by
    unfold chosen atPC next go
    rw [idx_eq room]
    by_cases h : v<0 <;> simp [h]
  rw [out] at t
  exact t

def verdict (a b : Int) (i j k l : Nat) : Prop :=
  a < b ∨ a=b ∧ WordBootRank.auxOrder i j k l

local instance (a b : Int) (i j k l : Nat) : Decidable (verdict a b i j k l) :=
  inferInstanceAs (Decidable (a<b ∨ a=b ∧ WordBootRank.auxOrder i j k l))

theorem branch (h : Placed pr p yes no) (r : Small b (p+7))
    (minus : (H.env .scale).val = -1) (one : (H.env .outer).val = 1)
    (a b' : Int)
    (ra : (H.env .old).val = a) (rb : (H.env .seen).val = b')
    (ab : Fits b (a-b')) (ba : Fits b (b'-a))
    (i j k l : Nat)
    (li : labelAt σ (.reg 1)=i) (lj : labelAt σ (.reg 2)=j)
    (lk : labelAt σ (.reg 3)=k) (ll : labelAt σ (.reg 4)=l) :
    ∃ q, Run C I pr (atPC σ H p) (.step (atPC σ H (if verdict a b' i j k l then yes else no))) q ∧
      q ≤ 24 := by
  have ab' := diff_eval H.main H.env .old .seen minus (by simpa only [ra,rb] using ab)
  have ba' := diff_eval H.main H.env .seen .old minus (by simpa only [ra,rb] using ba)
  rw [ra,rb] at ab'
  rw [ra,rb] at ba'
  have p0 : Small b p := r.down (by omega)
  have p1 : Small b (p+1) := r.down (by omega)
  have s0 := branch_at (C:=C) (I:=I) (σ:=σ) p0 (h.atCode 0 (by decide)) ab' one
  by_cases lo : a<b'
  · have yesV : verdict a b' i j k l := Or.inl lo
    rw [ite_eq_left yesV]
    rw [ite_eq_left (show a-b'<0 by omega)] at s0
    exact ⟨10,.one s0,by decide⟩
  rw [ite_eq_right (show ¬a-b'<0 by omega)] at s0
  have s1 := branch_at (C:=C) (I:=I) (σ:=σ) p1 (h.atCode 1 (by decide)) ba' one
  by_cases gt : b'<a
  · have noV : ¬verdict a b' i j k l := by unfold verdict; omega
    rw [ite_eq_right noV]
    rw [ite_eq_left (show b'-a<0 by omega)] at s1
    exact ⟨20,.more s0 (.one s1),by decide⟩
  rw [ite_eq_right (show ¬b'-a<0 by omega)] at s1
  have e : a=b' := by omega
  have eqV : verdict a b' i j k l ↔ WordBootRank.auxOrder i j k l := by rw [e]; simp [verdict]
  simp only [eqV]
  obtain ⟨q,t,bound⟩ := WordBootAuxCPU.tie_break (C:=C) (I:=I) (σ:=σ) (H:=H)
    h.aux r i j k l li lj lk ll
  exact ⟨10+(10+q),.more s0 (.more s1 t),by omega⟩

section Legacy
open PortEvent
open PortController (grand slot Written)
open ParityPriceDigits (count)
variable {P : Type} [IntModule P] [LE P] [DecidableLE P] [LT P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P] {u : Input F P} {sc : Scalars P}
  {x : Ctrl F P}

omit [Field F] [DecidableEq F] in
theorem word_semantics (w : Written sc u x (grand u)) {i j k l : Nat}
    (hi : i<u.m) (hj : j<count u) (hk : k<u.m) (hl : l<count u)
    (a v : Int)
    (le : a≤v ↔ x.value (slot j)≤x.value (slot l))
    (rev : v≤a ↔ x.value (slot l)≤x.value (slot j)) :
    verdict a v i j k l ↔ gap u x i j≤gap u x k l := by
  rw [WordBootRank.gap_index w hi hj hk hl,←le,←rev]
  unfold verdict
  constructor
  · rintro (lo|⟨e,hit⟩)
    · exact ⟨by omega,fun h => False.elim (by omega)⟩
    · exact ⟨by omega,fun _ => hit⟩
  · intro ⟨lo,hit⟩
    by_cases e : a=v
    · exact Or.inr ⟨e,hit (by omega)⟩
    exact Or.inl (by omega)

theorem branch_legacy (h : Placed pr p yes no) (r : Small b (p+7))
    (minus : (H.env .scale).val = -1) (one : (H.env .outer).val = 1)
    (w : Written sc u x (grand u)) {i j k l : Nat}
    (hi : i<u.m) (hj : j<count u) (hk : k<u.m) (hl : l<count u)
    (a v : Int) (ra : (H.env .old).val = a) (rb : (H.env .seen).val = v)
    (ab : Fits b (a-v)) (ba : Fits b (v-a))
    (le : a≤v ↔ x.value (slot j)≤x.value (slot l))
    (rev : v≤a ↔ x.value (slot l)≤x.value (slot j))
    (li : labelAt σ (.reg 1)=i) (lj : labelAt σ (.reg 2)=j)
    (lk : labelAt σ (.reg 3)=k) (ll : labelAt σ (.reg 4)=l) :
    ∃ q, Run C I pr (atPC σ H p)
      (.step (atPC σ H (if gap u x i j≤gap u x k l then yes else no))) q ∧ q≤24 := by
  obtain ⟨q,run,fee⟩ := branch (C:=C) (I:=I) h r minus one a v ra rb ab ba i j k l li lj lk ll
  have e := word_semantics w hi hj hk hl a v le rev
  exact ⟨q,by simpa only [e] using run,fee⟩
end Legacy

#print axioms branch_legacy
#print axioms branch
end WordBootPrimaryCPU
