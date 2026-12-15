import WordCPUAddress
import StencilCode
/-! A mixed-code linker: squash non-field instructions to abort and
simulate a successful ordinary segment in situ. No source prefix
starting at program counter zero, price oracle or external execution
assumption is needed for this compositional rule. -/
namespace WordRAM.FieldCPU
open Ordinary Native ParityCode Lean.Grind ParityRectRun
open Address (price static Bounded)
open RollCode (pack Tape)
set_option maxHeartbeats 2000000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {b f n j k pc : Nat} {sc : Scalars P} {u : Input F P}
  {C : Codec F f} {H : File b} {weights : Ix b→ Word b}
  {x y z : Ctrl F P} {q : List Code} {o : Out b f}

def plain : Code→Inst
  | .ordinary op => if price op then .abort else op
  | _ => .abort

def erase (q : List Code) := q.map plain

theorem erased (q : List Code) (i : Nat) :
    (erase q).getD i .abort=plain (q.getD i (.ordinary .abort)) := by
  induction q generalizing i with
  | nil => simp [erase,List.getD,plain,price]
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem plainOp (a : Code) (s : ParityCode.decode sc u x (plain a)=.step y) :
    a=.ordinary (plain a) ∧ price (plain a)=false := by
  cases a <;> try contradiction
  next op =>
    simp only [plain] at *
    cases e : price op with
    | true => rw [e] at s;contradiction
    | false => simp [e]

def state (C : Codec F f) (H : File b) (x : Ctrl F P) : Machine b f :=
  ⟨lower b C x,H⟩

theorem single (p : code (erase q) sc u x=.step y)
    (size : Size b u x) (fit : Small b (static (erase q))) :
    Tick C ⟨image b C u,weights⟩ q (state C H x) (.step (state C H y)) 1 := by
  unfold code at p
  have e:=p
  rw [erased] at e
  obtain ⟨op,no⟩:=plainOp _ e
  have a := Address.ok _ (fit.down (Address.static_ok (erase q) x.pc)) (by rw [erased];exact no)
  have g:=simulate sc C size _ a
  rw [p] at g
  have eq : fetch q (lower b C x)=.ordinary ((erase q).getD x.pc .abort) := by
    rw [erased]
    simpa only [fetch,lower,idx_eq size.pc] using op
  change Do C _ _ _ (fetch q (lower b C x)) _ _
  rw [eq]
  have step:=Do.core (C:=C) (I:=InputROM.mk (image b C u) weights) (σ:=lower b C x)
    (H:=H) ((erase q).getD x.pc .abort)
  dsimp only at step
  rw [g] at step
  exact step

structure Start (q : List Code) (u : Input F P) (x : Ctrl F P) (n : Nat) : Prop where
  moves : Bounded x n
  prog : static (erase q)≤n
  rows : u.m≤n
  pairs : u.g≤n
  columns : u.n≤n

theorem carry (p : Segment (code (erase q) sc u) x y j)
    (pre : Start q u x n) (space : Small b (n+j)) :
    Start q u y (n+j) ∧ (Run C ⟨image b C u,weights⟩ q (state C H y) o k →
      Run C ⟨image b C u,weights⟩ q (state C H x) o (j+k)) := by
  induction p generalizing n with
  | stay x => exact ⟨pre,by simp⟩
  | @go x y z j step _ ih =>
    have sm:=space.down (Nat.le_add_right _ _)
    have size : Size b u x :=
      ⟨sm.down pre.rows,sm.down pre.pairs,sm.down pre.columns,sm.down pre.moves.1,
        fun i=>sm.down (pre.moves.2 i)⟩
    have next : Start q u y (n+1) :=
      ⟨Address.growth pre.moves (Nat.le_trans (Address.static_ok _ _) pre.prog) step,
        Nat.le_succ_of_le pre.prog,Nat.le_succ_of_le pre.rows,
        Nat.le_succ_of_le pre.pairs,Nat.le_succ_of_le pre.columns⟩
    rw [show n+(j+1)=n+1+j by omega] at space ⊢
    obtain ⟨fin,tail⟩:=ih next space
    refine ⟨fin,fun run=>?_⟩
    rw [show j+1+k=1+(j+k) by omega]
    exact .more (single step size (sm.down pre.prog)) (tail run)

#print axioms carry
end WordRAM.FieldCPU
