import WordFieldLink
import PortChartMaterial
/-! Runtime lowering for the two dense pivot sweeps: the register script,
field normalization and both pivot maps use *no* price instruction. -/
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

namespace Gauss
open PortChart PortPivot PortController PortEvent
open StencilPort (header)
open TensorBlocks (Table)
variable {D : Job F P} {T : TensorBlocks.Table} {front back : List Code}

def loader (T : TensorBlocks.Table) := PortChart.block [.lit 36 3] ;;ₚ materialize (RollRoute.reserve T) (header T)

def core (T : TensorBlocks.Table) (pc : Nat) := ((loader T).emit pc).map Code.ordinary

theorem cleanCode (T : TensorBlocks.Table) (pc : Nat) : clean ((loader T).emit pc) := by
  have ok : ((loader T).emit pc).all (fun a=> !(price a)) = true := by rfl
  intro i hi
  simpa using (List.all_eq_true.mp ok i hi)

theorem eraseCore (T : TensorBlocks.Table) (front back : List Code) :
    erase (front++core T front.length++back) =
    erase front ++ (loader T).emit (erase front).length ++ erase back := by
  have h:=shrink (cleanCode T front.length)
  have eq : (erase front).length=front.length:=List.length_map _
  rw [eq]
  unfold erase at h ⊢
  simp only [List.map_append,core,h]

def linkCore (front : List Code) (T : TensorBlocks.Table) (ret : Nat) (back : List Code) :=
  front++core T front.length++(.ordinary (.jump ret))::back

theorem lowerCore (C : Codec F f) (H : File b) (weights : Ix b→Word b)
    (sc : Scalars P) (front back : List Code) (ret : Nat)
    (r : PortChart.Runs sc u (loader T) x y k)
    (pre : Start (linkCore front T ret back) u (jump x front.length) n)
    (space : Small b (n+k)) :
    ∃ j,j≤k ∧ Start (linkCore front T ret back) u
      (jump y (front.length+(loader T).size)) (n+j) ∧
      Native.Run C ⟨image b C u,weights⟩ (linkCore front T ret back)
        (state C H (jump x front.length))
        (.step (state C H (jump y ret))) (j+1) := by
  obtain ⟨j,le,g⟩:=r (erase front) (erase (.ordinary (.jump ret)::back))
  rw [←eraseCore,show (erase front).length=front.length from List.length_map _] at g
  have room:=space.down (Nat.add_le_add_left le n)
  obtain ⟨endAt,tail⟩:=carry (C:=C) (H:=H) (weights:=weights)
    (o:=.step (state C H (jump y ret))) (k:=1) g pre room
  refine ⟨j,le,endAt,tail (.one ?_)⟩
  let z := jump y (front.length+(loader T).size)
  have ok : Small b z.pc := room.down endAt.moves.1
  have pos : z.pc=(front++core T front.length).length := by
    simp [z,jump,core,(loader T).length]
  change Do C _ _ _ (fetch _ (lower b C z)) _ _
  rw [Native.fetch,show (lower b C z).pc.val = z.pc from idx_eq ok,pos]
  have fetchEq : (linkCore front T ret back).getD (front++core T front.length).length (.ordinary .abort) =
      .ordinary (.jump ret) := by simp [linkCore,List.getD]
  unfold linkCore at fetchEq
  rw [fetchEq]
  exact .core _

#print axioms lowerCore
end Gauss
end WordRAM.FieldCPU
