import PortClassPair
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Exact four-class ABI. A start word and two input banks suffice;
the arrays, boundaries and order are consequences of this program. -/
namespace PortClass
open Lean.Grind ParityMachine ParityCode ParityRectRun PortChart
open PortRoster (Roster Slot)
open PeelArray (Block)
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {F P : Type} {x y z : Ctrl F P} {u : Input F P}
    {M B Q T i j k A p q l d : Nat} {r : Roster} {g : Nat→Nat}
    {plus row : Bool} {L : List Nat}

def cmd := pair 27 true ;;ₚ block [.mov 31 30] ;;ₚ pair 31 false

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P}


theorem run (sc : Scalars P) (u : Input F P) (h : Start x M B T Q r g) :
    ∃ y, Runs sc u cmd x y (72*M+35) ∧ Done x y M Q r g := by
  have lo := h.layout.lo
  have a := bound M r g true true
  have b := bound M r g true false
  have c := bound M r g false true
  have d := bound M r g false false
  let p := Q+(group M r g true true).length
  let q := p+(group M r g true false).length
  let s := q+(group M r g false true).length
  obtain ⟨v,i,k⟩ := pairRun sc u true h.toImage h.layout (Nat.le_refl _) (by omega)
    (by decide : 27≤27) (by decide) h.output
  let w := setI v 31 (v.index 30)
  have mov : Runs sc u (block [.mov 31 30]) v w 1 := straight sc u v _
  have same (i : Nat) (e : i≠31) : w.index i=v.index i := set_ne v _ e
  have dest : w.index 31=q := k.stop
  have img := k.data.copy (y:=w) h.layout (fun i a _=>same _ (by omega))
  obtain ⟨y,j,m⟩ := pairRun sc u false img h.layout (show Q≤q by omega)
    (by omega) (by decide : 27≤31) (by decide) dest
  have low (i : Nat) (a : 21<i) (b : i≤30) : y.index i=v.index i :=
    (m.keep i (by omega) (by omega)).trans (same _ (by omega))
  have early (i : Nat) (a : Q≤i) (b : i<q) : y.index i=v.index i :=
    (m.keep i (by omega) (.inl b)).trans (same _ (by omega))
  have v₀ : y.index 27=Q :=
    (low 27 (by decide) (by decide)).trans ((k.keep _ (by decide) (by omega)).trans h.output)
  have v₁ : y.index 28=p := (low 28 (by decide) (by decide)).trans k.mid
  have v₂ : y.index 29=p := (low 29 (by decide) (by decide)).trans k.again
  have v₃ : y.index 30=q := (low 30 (by decide) (by decide)).trans k.stop
  have v₄ : y.index 31=q := (m.keep _ (by decide) (by omega)).trans dest
  have v₅ : y.index 32=s := m.mid
  have v₆ : y.index 33=s := m.again
  have v₇ : y.index 34=s+(group M r g false false).length := m.stop
  refine ⟨y,(i.seq (mov.seq j)).mono (by omega),⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,v₀,
    ⟨v₁.trans v₂.symm,v₃.trans v₄.symm,v₅.trans v₆.symm⟩,by omega,?_,
    m.field.trans k.field,m.val.trans k.val,m.res.trans k.res⟩
  · rw [v₀];exact k.left.copy (fun i a b=>early _ a (by omega))
  · rw [v₀];exact v₁
  · rw [v₂];exact k.right.copy (fun i a b=>early _ (by omega) b)
  · rw [v₂];exact v₃
  · rw [v₄];exact m.left
  · rw [v₄];exact v₅
  · rw [v₆];exact m.right
  · rw [v₆];exact v₇
  intro i e z
  exact (m.keep i (by omega) (by omega)).trans ((same i (by omega)).trans
    (k.keep i (by omega) (by omega)))

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem Done.image (h : Done x y M Q r g) (lay : Layout M B T Q)
    (old : Image x M B T r g) : Image y M B T r g :=
  old.copy lay (fun i a b=>h.keep i (by omega) b)

#print axioms run
#print axioms Done.image
end PortClass
