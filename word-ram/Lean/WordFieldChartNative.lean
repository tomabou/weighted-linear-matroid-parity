import WordFieldGauss
import PortScanArena

/-! Lower an original relocatable controller command when every emitted
opcode is a field/index instruction. The no-price premise is checked
structurally for each reused numeric command, not assumed for the full
legacy restart. -/
namespace WordRAM.FieldCPU.ChartNative
open Lean.Grind Ordinary Native ParityCode ParityRectRun
open PortChart (Check Runs)
open Address (price static)
set_option maxRecDepth 7600
set_option maxHeartbeats 1400000

def Clean (c : PortChart.Cmd) := ∀ pc,clean (c.emit pc)

theorem Clean.skip : Clean PortChart.skip := fun _ _ h => False.elim (List.not_mem_nil h)
theorem Clean.lift (c : StencilCode.Cmd) : Clean (PortScanArena.lift c) := stencil c

theorem Clean.fork {d : Check} {yes no : PortChart.Cmd}
    (a : ∀ i,price (d.op i)=false) (y : Clean yes) (n : Clean no) : Clean (PortChart.fork d yes no) :=
  fun _=>(((clean.one (a _)).cat (n _)).cat (clean.one rfl)).cat (y _)

theorem Clean.seq {a b : PortChart.Cmd} (x : Clean a) (y : Clean b) : Clean (PortChart.seq a b) :=
  fun _=>(x _).cat (y _)

theorem Clean.loop {d : Check} {c : PortChart.Cmd}
    (a : ∀ i,price (d.op i)=false) (h : Clean c) : Clean (PortChart.loop d c) :=
  fun _=>((clean.one (a _)).cat (h _)).cat (clean.one rfl)

def body (c : PortChart.Cmd) (pc : Nat) := (c.emit pc).map Native.Code.ordinary
def code (c : PortChart.Cmd) (front : List Native.Code) (ret : Nat) (back : List Native.Code) :=
  front++body c front.length++(.ordinary (.jump ret))::back

theorem erasing (c : PortChart.Cmd) (safe : Clean c) (front back : List Native.Code) (ret : Nat) :
    erase (code c front ret back)=
      erase front++c.emit (erase front).length++erase (.ordinary (.jump ret)::back) := by
  rw [show (erase front).length=front.length from List.length_map _]
  have p := shrink (safe front.length)
  unfold code body erase
  unfold erase at p
  simp only [List.map_append,p]

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {u : Input F P} {sc : Scalars P} {b f n k : Nat} {x y : Ctrl F P}

theorem run (C : Codec F f) (H : File b) (weights : Ix b→Word b)
    (front back : List Native.Code) (ret : Nat) (c : PortChart.Cmd) (safe : Clean c)
    (r : Runs sc u c x y k)
    (pre : Start (code c front ret back) u (jump x front.length) n)
    (space : Small b (n+k)) :
    ∃ j,j≤k ∧ Start (code c front ret back) u (jump y (front.length+c.size)) (n+j) ∧
      Native.Run C ⟨image b C u,weights⟩ (code c front ret back) (state C H (jump x front.length))
        (.step (state C H (jump y ret))) (j+1) := by
  obtain ⟨j,le,g⟩:=r (erase front) (erase (.ordinary (.jump ret)::back))
  rw [←erasing c safe,show (erase front).length=front.length from List.length_map _] at g
  have room := space.down (Nat.add_le_add_left le n)
  obtain ⟨endAt,tail⟩ := carry (C:=C) (H:=H) (weights:=weights)
    (o:=.step (state C H (jump y ret))) (k:=1) g pre room
  refine ⟨j,le,endAt,tail (.one ?_)⟩
  let z := jump y (front.length+c.size)
  have ok : Small b z.pc := room.down endAt.moves.1
  have pos : z.pc=(front++body c front.length).length := by
    simp [z,jump,body,c.length]
  change Do C _ _ _ (fetch _ (lower b C z)) _ _
  rw [Native.fetch,show (lower b C z).pc.val = z.pc from idx_eq ok,pos]
  have fetchEq : (code c front ret back).getD (front++body c front.length).length (.ordinary .abort) =
      .ordinary (.jump ret) := by simp [code,List.getD]
  rw [fetchEq]
  exact .core _

#print axioms run
end WordRAM.FieldCPU.ChartNative
