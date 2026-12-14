import PortShadowSweep
/-! The temporary owner permutation really is inverted on every high
index, even if its original contents described a live painted path. -/
namespace PortShadow
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open ForestLine.Executable (Desk Frontline Book)
open PortArm (owner slot Directory)
open PortArm.Donor (Tagged)
open PortRoster.Stem (encode)
open PortChart.Exit (Books velocity)
open PortScanArena (mark Arena)
open PortChart.Replay (Untouched hop hopRun jumped)
open PortScrub (Start atStep atRun roles tags)
open PortClockShift (code)
open PortDeadlineMerge (key)
open PortLaunch.Records (ptr)
open ParityGuard (Role)
open ParityPrice (Lex)
set_option maxHeartbeats 1400000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E H J K L M N R S T U V W X Y Z : Nat}
  {f : Frontline F P} {w : Books P} {s : Book P} {δ : Lex P}
  {a : Desk F P} {tag : Nat→Option Nat}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P}

theorem restored (f₁ : Flip x y T N N) (pulse : Swept y z T N D N)
    (f₂ : Flip z v T N N) (lo : 49≤T) :
    ∀j,j<10 ∨ 29<j → v.index j=x.index j := by
  intro j h
  by_cases a : ∃i<N,j=owner T N i
  · obtain ⟨i,hi,rfl⟩ := a
    rw [f₂.left i hi,pulse.same _ (by unfold donor tags;omega),f₁.right i hi]
  by_cases b : ∃i<N,j=donor T N i
  · obtain ⟨i,hi,rfl⟩ := b
    rw [f₂.right i hi,pulse.same _ (by unfold owner;omega),f₁.left i hi]
  have n : ∀i<N,j≠owner T N i ∧ j≠donor T N i :=
    fun i hi=>⟨fun c=>a ⟨i,hi,c⟩,fun c=>b ⟨i,hi,c⟩⟩
  rw [f₂.ix j (by omega) n,pulse.same _ (by omega),f₁.ix j (by omega) n]

theorem Flip.slotRead (h : Flip x y T N N) (d : Directory T N x s)
    (hi : i<N) (lo : 49≤T) : y.index (slot T i)=owner T N (s.g.block i) := by
  rw [h.ix _ (by unfold slot;omega) (by unfold slot owner donor tags;intro k l;omega)]
  exact d.slots.addr i hi

theorem gateMotion (m : Option Nat) (r : Role) (i : Nat) (w δ : Lex P) :
    ParityGuard.move (PortRefresh.Raw.decode (gate (encode m) i (code r))) w δ =
      w+(match m with
      | none => ParityGuard.move r 0 δ
      | some d => if i=d then ParityGuard.move r 0 δ else 0) := by
  cases m with
  | none => rw [show gate (encode none) i (code r)=code r by simp [gate,encode],
      PortRefresh.Raw.decodeCode];cases r <;> simp only [ParityGuard.move] <;> grind only
  | some d =>
    by_cases a : i=d
    · subst i
      rw [show gate (encode (some d)) d (code r)=code r by simp [gate,encode],
        PortRefresh.Raw.decodeCode]
      cases r <;> simp only [ite_true,ParityGuard.move] <;> grind only
    rw [show gate (encode (some d)) i (code r)=code .idle by
      simp [gate,encode,Ne.symm a,PortClockShift.code],PortRefresh.Raw.decodeCode]
    simp only [ite_eq_right a,ParityGuard.move];grind only

theorem Flip.rateEq (h : Flip x y T N N) (dir : Directory T N x a.s)
    (d : Tagged T N x tag) (hi : i<N) (lo : 49≤T)
    (r : x.index (roles T N+i)=code (a.s.g.role i)) (w δ : Lex P) :
    ParityGuard.move (rate y T N i) w δ=w+velocity a tag δ i := by
  have e := dir.slots.bounded _ hi
  have rr := h.ix (roles T N+i) (by unfold roles;omega)
    (by unfold owner donor tags roles; intro j k;omega)
  have read : y.index (owner T N (a.s.g.block i))=encode (tag (a.s.g.block i)) :=
    (h.left _ e).trans (d _ e)
  rw [rate,word,h.slotRead dir hi lo,read,rr,r,gateMotion,velocity]
  cases tag (a.s.g.block i) with
  | none => rfl
  | some j => by_cases eq : i=j <;> simp [eq]

#print axioms restored
#print axioms Flip.slotRead
#print axioms gateMotion
#print axioms Flip.rateEq

end PortShadow
