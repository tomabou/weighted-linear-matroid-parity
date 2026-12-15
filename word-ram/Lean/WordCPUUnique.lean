import WordCPUStage

namespace WordRAM
variable {b f p q : Nat} {h h' h'' : Mem b} {ρ : Env b}
  {x y : Int} {e : Expr} {c : Cmd}

theorem Eval.fits (run : Eval h ρ e x p) : Fits b x := by
  induction run using Eval.rec (motive_2 := fun _ _ _ _ _ z _ _ => Fits b z) with
  | zero | start => exact fits_zero
  | @reg v r => exact (v r).property
  | @load _ a _ _ _ i j k => exact (h a (idx b i) (idx b j) (idx b k)).property
  | add | mul | quot | yes | no | fold | step => assumption

theorem Eval.unique (run : Eval h ρ e x p) : ∀ {y q}, Eval h ρ e y q → x=y ∧ p=q := by
  induction run using Eval.rec (motive_2 := fun v i a body k z t _ =>
    ∀ {z' t'}, Iter h v i a body k z' t' → z=z' ∧ t=t') with
  | zero | reg => intro _ _ other; cases other; exact ⟨rfl,rfl⟩
  | start => rename_i other; cases other; exact ⟨rfl,rfl⟩
  | load _ _ _ hx hy ht =>
    intro _ _ other
    cases other with
    | load ex ey et =>
      obtain ⟨e1,rfl⟩ := hx ex
      obtain ⟨e2,rfl⟩ := hy ey
      obtain ⟨e3,rfl⟩ := ht et
      simp only [Int.ofNat_inj] at e1 e2 e3
      subst_vars
      exact ⟨rfl,rfl⟩
  | add _ _ _ hx hy =>
    intro _ _ other
    cases other with
    | add ex ey _ =>
      obtain ⟨rfl,rfl⟩ := hx ex
      obtain ⟨rfl,rfl⟩ := hy ey
      exact ⟨rfl,rfl⟩
  | mul _ _ _ hx hy =>
    intro _ _ other
    cases other with
    | mul ex ey _ =>
      obtain ⟨rfl,rfl⟩ := hx ex
      obtain ⟨rfl,rfl⟩ := hy ey
      exact ⟨rfl,rfl⟩
  | quot _ _ nz eq _ hx hy =>
    intro _ _ other
    cases other with
    | quot ex ey _ eq' _ =>
      obtain ⟨rfl,rfl⟩ := hx ex
      obtain ⟨rfl,rfl⟩ := hy ey
      exact ⟨Int.eq_of_mul_eq_mul_left nz (eq.symm.trans eq'),rfl⟩
  | yes _ _ hx hy =>
    intro _ _ other
    cases other with
    | no ex nz _ => exact False.elim (nz (hx ex).1.symm)
    | yes ex ey =>
      obtain ⟨_,rfl⟩ := hx ex
      obtain ⟨rfl,rfl⟩ := hy ey
      exact ⟨rfl,rfl⟩
  | no _ nz _ hx hy =>
    intro _ _ other
    cases other with
    | yes ex _ => exact False.elim (nz (hx ex).1)
    | no ex _ ez =>
      obtain ⟨_,rfl⟩ := hx ex
      obtain ⟨rfl,rfl⟩ := hy ez
      exact ⟨rfl,rfl⟩
  | fold _ _ hx hl =>
    intro _ _ other
    cases other with
    | fold en body =>
      obtain ⟨e,rfl⟩ := hx en
      have exactN := Int.ofNat_inj.mp e
      cases exactN
      obtain ⟨rfl,rfl⟩ := hl body
      exact ⟨rfl,rfl⟩
  | step _ _ _ _ prev hx =>
    rename_i other
    cases other with
    | step before _ _ term =>
      obtain ⟨rfl,rfl⟩ := prev before
      obtain ⟨rfl,rfl⟩ := hx term
      exact ⟨rfl,rfl⟩

theorem Exec.unique (run : Exec h ρ c h' p) :
    ∀ {h'' q}, Exec h ρ c h'' q → h'=h'' ∧ p=q := by
  induction run using Exec.rec (motive_2 := fun v r i body k z t _ =>
    ∀ {z' t'}, Steps v r i body k z' t' → z=z' ∧ t=t') with
  | start => rename_i other; cases other; exact ⟨rfl,rfl⟩
  | store x y t z =>
    intro _ _ other
    cases other with
    | store ex ey et ez =>
      obtain ⟨e1,rfl⟩ := x.unique ex
      obtain ⟨e2,rfl⟩ := y.unique ey
      obtain ⟨e3,rfl⟩ := t.unique et
      obtain ⟨rfl,rfl⟩ := z.unique ez
      simp only [Int.ofNat_inj] at e1 e2 e3
      subst_vars
      exact ⟨rfl,rfl⟩
  | both _ _ hx hy =>
    intro _ _ other
    cases other with
    | both ex ey =>
      obtain ⟨rfl,rfl⟩ := hx ex
      obtain ⟨rfl,rfl⟩ := hy ey
      exact ⟨rfl,rfl⟩
  | loop en _ hl =>
    intro _ _ other
    cases other with
    | loop ex body =>
      obtain ⟨e,rfl⟩ := en.unique ex
      have exactN := Int.ofNat_inj.mp e
      cases exactN
      obtain ⟨rfl,rfl⟩ := hl body
      exact ⟨rfl,rfl⟩
  | step _ _ _ prev hx =>
    rename_i other
    cases other with
    | step before _ term =>
      obtain ⟨rfl,rfl⟩ := prev before
      obtain ⟨rfl,rfl⟩ := hx term
      exact ⟨rfl,rfl⟩

namespace Native
open Ordinary Lean.Grind
variable {F : Type} [Field F] [DecidableEq F]
  {C : Codec F f} {I : InputROM b f} {σ : State b f} {H : File b}
  {op : Code} {o o' : Out b f} {code : List Code} {s t : Machine b f}

theorem Do.unique (a : Do C I σ H op o p) (d : Do C I σ H op o' q) : o=o' ∧ p=q := by
  cases a with
  | core | capture | lit | weight | prepare => cases d; exact ⟨rfl,rfl⟩
  | compute run _ =>
    cases d with
    | compute e _ =>
      obtain ⟨rfl,rfl⟩ := run.unique e
      exact ⟨rfl,rfl⟩
  | execute run =>
    cases d with
    | execute e =>
      obtain ⟨rfl,rfl⟩ := run.unique e
      exact ⟨rfl,rfl⟩
  | branch a b =>
    cases d with
    | branch e d =>
      obtain ⟨rfl,rfl⟩ := a.unique e
      obtain ⟨rfl,rfl⟩ := b.unique d
      exact ⟨rfl,rfl⟩

theorem Tick.unique (a : Tick C I code s o p) (d : Tick C I code s o' q) : o=o' ∧ p=q :=
  Do.unique a d

theorem Run.append (a : Run C I code s (.step t) p) (d : Run C I code t o q) :
    Run C I code s o (p+q) := by
  generalize eq : Out.step t = z at a
  induction a with
  | one op => cases eq; exact .more op d
  | more op _ ih => rw [Nat.add_assoc]; exact .more op (ih eq)

theorem Run.unique {x y : Option (Stream b)}
    (a : Run C I code s (.finish x) p) (d : Run C I code s (.finish y) q) : x=y ∧ p=q := by
  generalize eq : Out.finish x = z at a
  induction a generalizing q with
  | one op =>
    cases eq
    cases d with
    | one other =>
      obtain ⟨e,rfl⟩ := op.unique other
      cases e
      exact ⟨rfl,rfl⟩
    | more other _ => cases (op.unique other).1
  | more op _ ih =>
    cases eq
    cases d with
    | one other => cases (op.unique other).1
    | more other rest =>
      obtain ⟨e,rfl⟩ := op.unique other
      cases e
      obtain ⟨rfl,rfl⟩ := ih rest rfl
      exact ⟨rfl,rfl⟩
#print axioms Run.unique
end Native
end WordRAM
