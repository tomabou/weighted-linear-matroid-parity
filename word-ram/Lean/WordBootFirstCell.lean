import WordBootReplace

/-! Native first-search cell with real field checks, constants/scaled
prices, stable winner semantics, and an incumbent that satisfies the
published scan invariant after advancing the cursor. -/
namespace WordBootFirstCell
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary ParityCode PortEvent
open PortController (grand slot Written loc)
open ParityPriceDigits (count)
open WordBootAuxCPU (atPC)
open WordBootGate (sample stagedLines)

variable {b f : Nat} {F P : Type} [Field F] [DecidableEq F] [IntModule P]
  [LE P] [DecidableLE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {C : Codec F f} {I : InputROM b f} {σ : State b f} {H : File b}
  {pr : List Code} {p out : Nat} {u : Input F P} {sc : Scalars P}
  {x : Ctrl F P}

local instance (i j : Nat) : Decidable (hit u x i j) :=
  inferInstanceAs (Decidable (x.field (loc u i (2*j)) ≠ 0 ∨ x.field (loc u i (2*j+1)) ≠ 0))

structure Data (C : Codec F f) (σ : State b f) (H : File b) (u : Input F P) (x : Ctrl F P)
    (i j k l : Nat) : Prop where
  curRow : labelAt σ (.reg 1) = i
  curLine : labelAt σ (.reg 2) = j
  bestRow : labelAt σ (.reg 3) = k
  bestLine : labelAt σ (.reg 4) = l
  evenEntry : sample C σ (.ptr 11) = x.field (loc u i (2*j))
  oddEntry : sample C σ (.ptr 12) = x.field (loc u i (2*j+1))
  neg : (H.env .scale).val = -1
  one : (H.env .outer).val = 1
  mainEq : let a := get H.main .digit j 0 0
           let v := get H.main .digit l 0 0
           (a≤v ↔ x.value (slot j)≤x.value (slot l)) ∧
             (v≤a ↔ x.value (slot l)≤x.value (slot j))
  room : Fits b (get H.main .digit j 0 0 - get H.main .digit l 0 0) ∧
    Fits b (get H.main .digit l 0 0 - get H.main .digit j 0 0)

theorem advance (L : WordBootCell.Layout pr p (p+16) out)
    (R : WordBootReplace.Placed pr (p+16) out) (space : Small b (p+18))
    (regs : Small b 4) (w : Written sc u x (grand u))
    {i j k l : Nat} (dat : Data C σ H u x i j k l)
    (cj : i<u.m ∧ j<count u) (bl : k<u.m ∧ l<count u)
    (before : Least u x i j (gap u x k l)) :
    ∃ (z : State b f) (T : File b) (r s fee : Nat), Run C I pr (atPC σ H p) (.step (atPC z T out)) fee ∧ fee≤48 ∧
      z.data=σ.data ∧ z.out=σ.out ∧ T.main=H.main ∧ T.aux=H.aux ∧
      (T.env .scale).val=(H.env .scale).val ∧
      (T.env .outer).val=(H.env .outer).val ∧
      labelAt z (.reg 1)=i ∧ labelAt z (.reg 2)=j ∧
      labelAt z (.reg 3)=r ∧ labelAt z (.reg 4)=s ∧
      (r<u.m ∧ s<count u) ∧
      (∀ j, Small b j → j≠3 → j≠4 → labelAt z (.reg j)=labelAt σ (.reg j)) ∧
      Least u x i (j+1) (gap u x r s) := by
  obtain ⟨q,t,fee⟩ := WordBootCell.cell (C:=C) (I:=I) L
    (space.down (by omega : p+15≤p+18)) w
    cj.1 cj.2 bl.1 bl.2 dat.curRow dat.curLine dat.bestRow dat.bestLine
    dat.evenEntry dat.oddEntry dat.neg dat.one rfl rfl
    dat.room.1 dat.room.2 dat.mainEq.1 dat.mainEq.2
  have scale := WordBootCell.other_reg σ H .scale (by decide) (by decide) (by decide) (by decide)
  have outer := WordBootCell.other_reg σ H .outer (by decide) (by decide) (by decide) (by decide)
  by_cases nz : hit u x i j
  · rw [ite_eq_left nz] at t
    unfold WordBootCell.outcome at t
    by_cases chosen : gap u x i j≤gap u x k l
    · rw [ite_eq_left chosen] at t
      have finish := WordBootReplace.finish (C:=C) (I:=I) (σ:=σ) (H:=stagedLines σ H) R
        (by simpa only [Nat.add_assoc] using space)
      obtain ⟨a,b,c,d⟩ := WordBootReplace.update_reads σ regs
      refine ⟨WordBootReplace.update σ,stagedLines σ H,i,j,q+3,t.append finish,by omega,
        rfl,rfl,rfl,rfl,scale,outer,a.trans dat.curRow,b.trans dat.curLine,c.trans dat.curRow,d.trans dat.curLine,cj,fun _ hj a b => WordBootReplace.update_other σ regs hj a b,?_⟩
      exact before.step cj.1 cj.2 (.inl ⟨nz,rfl,chosen⟩)
    · rw [ite_eq_right chosen] at t
      have larger : gap u x k l≤gap u x i j :=
        (Std.le_total (a:=gap u x i j) (b:=gap u x k l)).resolve_left chosen
      exact ⟨σ,stagedLines σ H,k,l,q,t,by omega,rfl,rfl,rfl,rfl,scale,outer,
        dat.curRow,dat.curLine,dat.bestRow,dat.bestLine,bl,fun _ _ _ _ => rfl,before.step cj.1 cj.2 (.inr ⟨rfl,fun _=>larger⟩)⟩
  · rw [ite_eq_right nz] at t
    exact ⟨σ,H,k,l,q,t,by omega,rfl,rfl,rfl,rfl,rfl,rfl,
      dat.curRow,dat.curLine,dat.bestRow,dat.bestLine,bl,fun _ _ _ _ => rfl,before.step cj.1 cj.2 (.inr ⟨rfl,fun on=>False.elim (nz on)⟩)⟩

#print axioms advance
end WordBootFirstCell
