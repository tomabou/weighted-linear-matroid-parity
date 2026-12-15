import WordBootCell

/-! Copy the actual winning first-pivot cell into the two incumbent
registers. No arithmetic price state is rewritten. -/
namespace WordBootReplace
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary ParityCode
open WordBootAuxCPU (atPC inst jumpAt)
open WordBootGate (stagedLines)

def code (out : Nat) : List Code :=
  [.ordinary (.mov (.reg 3) (.reg 1)),
   .ordinary (.mov (.reg 4) (.reg 2)),
   .ordinary (.jump out)]

structure Placed (pr : List Code) (base out : Nat) : Prop where
  point : ∀ j<3, pr.getD (base+j) (.ordinary .abort) = (code out).getD j (.ordinary .abort)

theorem placed (front back : List Code) (out : Nat) :
    Placed (front++code out++back) front.length out := by
  constructor
  intro j h
  exact WordBootCell.embedded front (code out) back j h

variable {b f : Nat} {F : Type} [Field F] [DecidableEq F]
  {C : Codec F f} {I : InputROM b f} {σ : State b f} {H : File b}
  {pr : List Code} {p out : Nat}

def move (s : State b f) (a c : Nat) : State b f :=
  {s with ix := ParityMachine.put s.ix (idx b a) (s.ix (idx b c))}

theorem step_move {pc a c : Nat} (room : Small b pc)
    (entry : pr.getD pc (.ordinary .abort) = .ordinary (.mov (.reg a) (.reg c))) :
    Tick C I pr (atPC σ H pc) (.step (atPC (move σ a c) H (pc+1))) 1 := by
  apply inst room entry (R:=.step _)
  unfold dispatch si socket next go move
  simp only [idx_eq room]
  have eq : idx b (σ.ix (idx b c)).val = σ.ix (idx b c) := Fin.eq_of_val_eq (idx_eq (σ.ix (idx b c)).isLt)
  rw [eq]

def update (s : State b f) := move (move s 3 1) 4 2

theorem finish (g : Placed pr p out) (room : Small b (p+2)) :
    Run C I pr (atPC σ H p) (.step (atPC (update σ) H out)) 3 := by
  have t0 := step_move (C:=C) (I:=I) (σ:=σ) (H:=H) (a:=3) (c:=1)
    (room.down (show p≤p+2 by omega)) (g.point 0 (by decide))
  have t1 := step_move (C:=C) (I:=I) (σ:=move σ 3 1) (H:=H) (a:=4) (c:=2)
    (room.down (show p+1≤p+2 by omega)) (g.point 1 (by decide))
  have t2 := jumpAt (C:=C) (I:=I) (σ:=update σ) (H:=H) room (g.point 2 (by decide))
  exact .more t0 (.more t1 (.one t2))

theorem move_other (σ : State b f) {a c j : Nat}
    (sa : Small b a) (sj : Small b j) (ne : j≠a) :
      labelAt (move σ a c) (.reg j) = labelAt σ (.reg j) := by
  have h : idx b j ≠ idx b a := by
    intro e
    exact ne (by simpa only [idx_eq sa,idx_eq sj] using congrArg Fin.val e)
  simp [labelAt,socket,move,ParityMachine.put,h]

theorem move_read (σ : State b f) (a c : Nat) :
    labelAt (move σ a c) (.reg a) = labelAt σ (.reg c) := by
  simp [labelAt,socket,move,ParityMachine.put]

theorem update_reads (σ : State b f) (width : Small b 4) :
    labelAt (update σ) (.reg 1) = labelAt σ (.reg 1) ∧
    labelAt (update σ) (.reg 2) = labelAt σ (.reg 2) ∧
    labelAt (update σ) (.reg 3) = labelAt σ (.reg 1) ∧
    labelAt (update σ) (.reg 4) = labelAt σ (.reg 2) := by
  have small (i : Nat) (h : i≤4) : Small b i := width.down h
  unfold update
  refine ⟨?_,?_,?_,?_⟩
  · rw [move_other _ width (small 1 (by decide)) (by decide),
      move_other _ (small 3 (by decide)) (small 1 (by decide)) (by decide)]
  · rw [move_other _ width (small 2 (by decide)) (by decide),
      move_other _ (small 3 (by decide)) (small 2 (by decide)) (by decide)]
  · rw [move_other _ width (small 3 (by decide)) (by decide),move_read]
  · rw [move_read,move_other _ (small 3 (by decide)) (small 2 (by decide)) (by decide)]

theorem update_other (σ : State b f) (w : Small b 4) {j : Nat}
    (hj : Small b j) (a : j≠3) (b' : j≠4) :
    labelAt (update σ) (.reg j) = labelAt σ (.reg j) := by
  unfold update
  rw [move_other _ w hj b',move_other _ (w.down (by decide : 3≤4)) hj a]

#print axioms finish
#print axioms update_reads
end WordBootReplace
