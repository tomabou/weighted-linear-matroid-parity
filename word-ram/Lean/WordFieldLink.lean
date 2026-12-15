import WordFieldCPU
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
open StencilCode (emit size)
variable {X Y : Tape F} {c : StencilCode.Cmd}

def clean (p : Program) := ∀ i∈p,price i=false
theorem clean.cat {p t : Program} (g : clean p) (h : clean t) : clean (p++t) :=
  fun i m=>(List.mem_append.mp m).elim (g i) (h i)

theorem clean.one {op : Inst} (h : price op=false) : clean [op] :=
  fun _ m=>by rw [List.mem_singleton.mp m];exact h

theorem clean.loop {p : Program} (h : clean p) (i j k l : Nat) :
    clean (RollCode.branch i j k::(p++[.jump l])) :=
  (clean.one (op:=RollCode.branch i j k) rfl).cat (h.cat (clean.one rfl))

theorem tensor (n : Nat) (gs : List TensorTape.Gate) : clean (TensorTape.emit n gs) := by
  induction gs generalizing n with
  | nil => exact fun _ m=>False.elim (List.not_mem_nil m)
  | cons g gs ih =>
    have ok : price (TensorTape.instr n g)=false := by cases g <;> rfl
    exact (clean.one ok).cat (ih _)

theorem roll (c : RollCode.Cmd) (pc : Nat) : clean (RollCode.emit c pc) := by
  induction c generalizing pc with
  | skip => exact fun _ m=>False.elim (List.not_mem_nil m)
  | atom a => exact clean.one (by cases a <;> rfl)
  | gates => exact tensor _ _
  | seq l r ih jh => exact (ih _).cat (jh _)
  | loop i j c ih => exact (ih _).loop _ _ _ _

theorem stencil (c : StencilCode.Cmd) (pc : Nat) : clean (emit c pc) := by
  induction c generalizing pc with
  | skip => exact fun _ m=>False.elim (List.not_mem_nil m)
  | atom a => exact clean.one (by cases a <;> rfl)
  | part p => exact roll _ _
  | seq l r ih jh => exact (ih _).cat (jh _)
  | loop i j c ih => exact (ih _).loop _ _ _ _

def place (c : StencilCode.Cmd) (pc ret : Nat) :=
  (emit c pc).map Code.ordinary ++ [.ordinary (.jump ret)]

def link (front : List Code) (c : StencilCode.Cmd) (ret : Nat) (back : List Code) :=
  front ++ place c front.length ret ++ back

theorem shrink {p : Program} (h : clean p) : erase (p.map Code.ordinary) = p := by
  unfold erase
  rw [List.map_map]
  calc
    _ = p.map id := List.map_congr_left (fun i m => by simp [plain,h i m])
    _ = p := List.map_id p

theorem linked (front back : List Code) (c : StencilCode.Cmd) (ret : Nat) :
    erase (link front c ret back) =
      erase front ++ emit c (erase front).length ++ Inst.jump ret :: erase back := by
  have len : (erase front).length=front.length := List.length_map _
  rw [len]
  have h:=shrink (stencil c front.length)
  unfold link place erase
  unfold erase at h
  simp only [List.map_append,h,List.append_assoc,List.singleton_append]
  rfl

theorem tailPC (front back : List Code) (c : StencilCode.Cmd) (ret : Nat) :
    (link front c ret back).getD (front.length+size c) (.ordinary .abort) =
      .ordinary (.jump ret) := by
  let p:=front++(emit c front.length).map Code.ordinary
  have e : link front c ret back=p++(.ordinary (.jump ret))::back := by
    simp only [link,place,p,List.append_assoc,List.singleton_append]
  have len : front.length+size c=p.length := by simp [p,StencilCode.length]
  rw [e,len]
  simp [List.getD]

theorem run (sc : Scalars P) (C : Codec F f) (H : File b) (weights : Ix b→Word b)
    (front back : List Code) (ret : Nat) (r : StencilCode.Runs c X Y k)
    (pre : Start (link front c ret back) u (pack x X front.length) n)
    (space : Small b (n+k)) :
    ∃ j,j≤k ∧ Start (link front c ret back) u (pack x Y (front.length+size c)) (n+j) ∧
      Native.Run C ⟨image b C u,weights⟩ (link front c ret back)
        (state C H (pack x X front.length))
        (.step (state C H (pack x Y ret))) (j+1) := by
  obtain ⟨j,g,le⟩:=StencilCode.bounded sc u r x (erase front) (.jump ret::erase back)
  rw [←linked] at g
  have len : (erase front).length=front.length := List.length_map _
  rw [len] at g
  have room := space.down (Nat.add_le_add_left le n)
  obtain ⟨endAt,tail⟩:=carry (C:=C) (H:=H) (weights:=weights)
    (o:=.step (state C H (pack x Y ret))) (k:=1) g pre room
  refine ⟨j,le,endAt,tail (.one ?_)⟩
  let z := pack x Y (front.length+size c)
  have ok : Small b z.pc := room.down endAt.moves.1
  change Do C _ _ _ (fetch _ (lower b C z)) _ _
  rw [fetch,show (lower b C z).pc.val = front.length+size c from idx_eq ok,tailPC]
  exact .core _

#print axioms run
end WordRAM.FieldCPU
