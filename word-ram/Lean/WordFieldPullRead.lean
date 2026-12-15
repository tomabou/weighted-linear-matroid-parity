import WordFieldPull
namespace WordRAM.FieldCPU.Pull
open Ordinary Native ParityCode Lean.Grind ParityRectRun
open PortController (grand)
open ParityPriceDigits (count)
open ParityMachine (put)
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortEpoch.Physical.Sparse (reals)
open WordOrbit (Contact)
open Native.Pane (Directory)
open RollCode (Tape pack)
set_option maxHeartbeats 1700000
set_option maxRecDepth 7800
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f n j k pc t d R i : Nat} {sc : Scalars P} {u : Input F P}
  {C : Codec F f} {H G L : File b} {weights : Ix b→Word b}
  {x y z : Ctrl F P} {q : List Code} {s : Sheet F P}
  {X : Tape F} {name : Nat→Nat} {D N : Nat} {front back : List Code}
  {α : Nat→Int}

def init (H : File b) : File b := {H with env:=bind H.env .hit 1}
def dest (p : Nat) (flag : Bool) := if flag then p+11 else p+13

theorem advance {l z : Nat} (st : Start q u x n) (le : l≤n+z) :
    Start q u (jump x l) (n+z) :=
  ⟨⟨le,fun i=>Nat.le_trans (st.moves.2 i) (Nat.le_add_right ..)⟩,
   Nat.le_trans st.prog (Nat.le_add_right ..),Nat.le_trans st.rows (Nat.le_add_right ..),
   Nat.le_trans st.pairs (Nat.le_add_right ..),Nat.le_trans st.columns (Nat.le_add_right ..)⟩

variable (layout : Site q pc)
include layout

theorem warm (h : Banked H α d k) (st : Start q u x n)
    (pos : x.pc=pc+4) (cap : Small b (n+1)) :
    Reader (init H) α d k ∧ Start q u (jump x (pc+5)) (n+1) ∧
      Tick C (env C u weights) q (state C H x) (.step (state C (init H) (jump x (pc+5)))) 1 := by
  have nx:=st.moves.1
  have fit : Fits b 1:=cap.down (show 1≤n+1 by omega)
  refine ⟨⟨⟨h.tag,h.digits,h.bound⟩,WordRAM.decode fit⟩,advance st (by omega),?_⟩
  have pp : (lower b C x).pc.val=pc+4:=(idx_eq (cap.down (by omega : x.pc≤n+1))).trans pos
  change Do C _ _ _ (fetch q (lower b C x)) _ _
  rw [fetch,pp,layout 4 (by decide)]
  have step := Do.lit (C:=C) (I:=env C u weights) (σ:=lower b C x) (H:=H) .hit fit
  unfold onward Ordinary.next at step
  rw [pp] at step
  exact step

theorem probe (h : Reader H α d (k+1)) (st : Start q u x n) (pos : x.pc=pc+9)
    (ix : x.index 8=k) (cap : Small b (n+19)) :
    Start q u (jump x (dest pc (Pulse.even (α k)))) (n+19) ∧
    Native.Run C (env C u weights) q (state C H x)
      (.step (state C (mark H k) (jump x (dest pc (Pulse.even (α k)))))) 19 := by
  have nx:=st.moves.1
  have ixk := st.moves.2 8
  have small (i : Nat) (e : i≤n+19) := cap.down e
  have pp : (lower b C x).pc.val=pc+9:=(idx_eq (small x.pc (by omega))).trans pos
  have lab : labelAt (lower b C x) (.reg 8)=k := by
    change (WordRAM.idx b (x.index (WordRAM.idx b 8).val)).val=_
    rw [idx_eq (small 8 (by omega)),ix,idx_eq (small k (by omega))]
  let z := jump x (pc+10)
  have t : Tick C (env C u weights) q (state C H x)
      (.step (state C (mark H k) z)) 3 := by
    change Do C _ _ _ (fetch q (lower b C x)) _ _
    rw [fetch,pp,layout 9 (by decide)]
    have step := Do.capture (C:=C) (I:=env C u weights) (σ:=lower b C x) (H:=H) .dig (.reg 8)
    unfold onward Ordinary.next at step
    rw [pp,lab] at step
    exact step
  refine ⟨advance st (by unfold dest;split <;> omega),Run.more (q:=16) t (.one ?_)⟩
  have pn : (lower b C z).pc.val=pc+10:=idx_eq (small (pc+10) (by omega))
  change Do C _ _ _ (fetch q (lower b C z)) _ _
  rw [fetch,pn,layout 10 (by decide)]
  have step := Do.branch (C:=C) (I:=env C u weights) (σ:=lower b C z) (H:=mark H k)
    (target:=pc+13) (h.test (small 6 (by omega)) (small k (by omega))) .zero
  unfold chosen Ordinary.next at step
  simp only [pn,choose (h.bound k (by omega))] at step
  cases e : Pulse.even (α k) <;> simp only [e,ite_true,ite_false,Bool.true_eq_false,dest] at step ⊢ <;>
    exact step

#print axioms probe
end WordRAM.FieldCPU.Pull
