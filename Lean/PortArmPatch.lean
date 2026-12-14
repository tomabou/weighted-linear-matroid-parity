import PortArmDirectory
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Write the inherited predecessor pointer and fresh bud to the
actual leader. The unmodified address-to-id and gate maps need no
reinitialization. -/
namespace PortArm
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortChart.Replay (Untouched jumped hop hopRun)
open StencilPort (header)
open TensorBlocks (Table)
open PortBill (physical)
open PortScanArena (mark dynamic Stays Arena)
set_option maxHeartbeats 920000
set_option maxRecDepth 5000
variable {F P : Type} {x y z : Ctrl F P} {u : Input F P} {tab : Table}
  {N A B T L D t b i j p q k R : Nat} {f : Nat→Nat} {g : Nat→Bool}

open ForestLine.Executable (Book Cutout)
variable {W : Type} {s : Book W} {c : Cutout}

def update : List Atom := [.mov 11 26,.inc 11,.save 11 28,.inc 11,.save 11 23]

structure Patched (x y : Ctrl F P) (L : Nat) : Prop where
  prev : y.index (L+1)=x.index 28
  gate : y.index (L+2)=x.index 23
  keep : ∀ j,j≠11→j≠L+1→j≠L+2→y.index j=x.index j
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem patch [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    (sc : Scalars P) (u : Input F P) (addr : x.index 26=L) (hi : 37≤L) :
    ∃ y,Runs sc u (block update) x y 5 ∧ Patched x y L := by
  let a := setI (setI x 11 L) 11 (L+1)
  let b := setI a (L+1) (x.index 28)
  let w := setI b 11 (L+2)
  let y := setI w (L+2) (x.index 23)
  have saved : after sc x update=y := by
    have mv : after sc x [.mov 11 26,.inc 11]=a := by
      simp only [after,act,addr,set_eq];rfl
    have first : act sc a (.save 11 28)=b := by
      rw [act,show a.index 11=L+1 from set_eq _ _ _,
        show a.index 28=x.index 28 by rfl]
    have next : act sc b (.inc 11)=w := by
      rw [act,show b.index 11=L+1 from
        (set_ne _ _ (by omega)).trans (set_eq _ _ _)]
    have second : act sc w (.save 11 23)=y := by
      have get : w.index 23=x.index 23 := by
        unfold w b
        rw [set_ne _ _ (by decide),set_ne _ _ (by omega)];rfl
      rw [act,show w.index 11=L+2 from set_eq _ _ _,get]
    change after sc (after sc x [.mov 11 26,.inc 11]) [.save 11 28,.inc 11,.save 11 23]=y
    rw [mv,after,first,after,next,after,second]
    rfl
  refine ⟨y,by rw [←saved];exact straight sc u x _,?_,set_eq _ _ _,?_,rfl,rfl,rfl⟩
  · unfold y w b
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega),set_eq]
  intro j a' b' c'
  unfold y w b a
  rw [set_ne _ _ c',set_ne _ _ a',set_ne _ _ b',set_ne _ _ a',set_ne _ _ a']

variable [IntModule W] [LE W]

theorem refresh (h : Patched x y (owner T N (s.tipKey c))) (lo : 37≤T)
    (prev : x.index 28=pointer T (s.before c)) (gate : x.index 23=b)
    (old : Links T N x s) (slots : Slots T N x (s.fold c t b).g.block) :
    Directory T N y (s.fold c t b) := by
  refine ⟨⟨slots.bounded,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · intro i m
    rw [h.keep _ (by unfold slot;omega) (by unfold slot owner;omega)
      (by unfold slot owner;omega),slots.addr i m]
  · intro i m
    rw [h.keep _ (by unfold slot;omega) (by unfold slot owner;omega)
      (by unfold slot owner;omega),slots.name i m]
  · intro k m
    by_cases eq : k=s.tipKey c
    · subst k
      rw [h.prev,prev];simp [Book.fold]
    rw [h.keep _ (by unfold owner;omega) (by unfold owner;omega)
      (by unfold owner;omega),old.prev _ m];simp [Book.fold,eq]
  · intro k m
    by_cases eq : k=s.tipKey c
    · subst k
      rw [h.gate,gate];simp [Book.fold]
    rw [h.keep _ (by unfold owner;omega) (by unfold owner;omega)
      (by unfold owner;omega),old.gate _ m];simp [Book.fold,eq]
  intro k m
  rw [h.keep _ (by unfold owner;omega) (by unfold owner;omega)
    (by unfold owner;omega),old.name _ m]

#print axioms patch
#print axioms refresh
end PortArm
