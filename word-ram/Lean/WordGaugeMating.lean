import WordGaugeRoom
namespace WordRAM.FieldCPU.Mating
open Ordinary Native ParityCode Lean.Grind ParityRectRun
open Address (price static Bounded)
open RollCode (pack Tape)
open TensorBlocks (Table)
set_option maxHeartbeats 2000000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {b f n j k pc : Nat} {sc : Scalars P} {u : Input F P}
  {C : Codec F f} {H : File b} {weights : Ix b→ Word b}
  {x y z : Ctrl F P} {q : List Code} {o : Out b f}
variable {X Y : Tape F} {t : TensorBlocks.Table}
open PeelMachine (emit size)
open PeelSolve (cmd)

theorem cleanOp (a : PeelCode.Op) : price (PeelImage.instr a)=false := by
  cases a <;> rfl

theorem cleanPeel (t : TensorBlocks.Table) (c : PeelCode.Cmd) (pc : Nat) : clean (emit t c pc) := by
  induction c generalizing pc with
  | atom a => exact clean.one (cleanOp a)
  | probe up d =>
    exact (stencil _ _).cat ((clean.one (op:=.iszero _ _) rfl).cat (clean.one (cleanOp _)))
  | seq l r ih jh => exact (ih _).cat (jh _)
  | loop i j c ih => exact (ih _).loop _ _ _ _

def place (t : TensorBlocks.Table) (pc ret : Nat) :=
  (emit t cmd pc).map Code.ordinary ++ [.ordinary (.jump ret)]

def link (front : List Code) (t : TensorBlocks.Table) (ret : Nat) (back : List Code) :=
  front ++ place t front.length ret ++ back

theorem linked (front back : List Code) (t : TensorBlocks.Table) (ret : Nat) :
    erase (link front t ret back) =
      erase front ++ emit t cmd (erase front).length ++ Inst.jump ret :: erase back := by
  have len : (erase front).length=front.length := List.length_map _
  rw [len]
  have h:=shrink (cleanPeel t cmd front.length)
  unfold link place erase
  unfold erase at h
  simp only [List.map_append,h,List.append_assoc,List.singleton_append]
  rfl

theorem tailPC (front back : List Code) (t : TensorBlocks.Table) (ret : Nat) :
    (link front t ret back).getD (front.length+size t cmd) (.ordinary .abort) =
      .ordinary (.jump ret) := by
  let p:=front++(emit t cmd front.length).map Code.ordinary
  have e : link front t ret back=p++(.ordinary (.jump ret))::back := by
    simp only [link,place,p,List.append_assoc,List.singleton_append]
  have len : front.length+size t cmd=p.length := by simp [p,PeelMachine.length]
  rw [e,len]
  simp [List.getD]


theorem run (C : Codec F f) (H : File b) (weights : Ix b→Word b)
    (front back : List Code) (ret : Nat)
    (g : Segment (ParityCode.code (erase front ++ emit t cmd (erase front).length ++
      Inst.jump ret :: erase back) sc u) (pack x X (erase front).length)
      (pack x Y ((erase front).length+size t cmd)) j)
    (pre : Start (link front t ret back) u (pack x X front.length) n)
    (space : Small b (n+j)) :
    Start (link front t ret back) u (pack x Y (front.length+size t cmd)) (n+j) ∧
      Native.Run C ⟨image b C u,weights⟩ (link front t ret back)
        (state C H (pack x X front.length))
        (.step (state C H (pack x Y ret))) (j+1) := by
  rw [←linked] at g
  have len : (erase front).length=front.length := List.length_map _
  rw [len] at g
  obtain ⟨endAt,tail⟩:=carry (C:=C) (H:=H) (weights:=weights)
    (o:=.step (state C H (pack x Y ret))) (k:=1) g pre space
  refine ⟨endAt,tail (.one ?_)⟩
  let z := pack x Y (front.length+size t cmd)
  have ok : Small b z.pc := space.down endAt.moves.1
  change Do C _ _ _ (fetch _ (lower b C z)) _ _
  rw [fetch,show (lower b C z).pc.val = front.length+size t cmd from idx_eq ok,tailPC]
  exact .core _

#print axioms run
end WordRAM.FieldCPU.Mating
