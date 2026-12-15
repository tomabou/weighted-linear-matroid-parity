import WordBootGate
import WordCPUUnique

/-! One actual cell of the original first-pivot scan, with field reads,
two ordinary main-price loads, and the symbolic rank comparison. -/
namespace WordBootCell
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary ParityCode PortEvent
open PortController (grand slot Written loc)
open ParityPriceDigits (count)
open WordBootAuxCPU (atPC)
open WordBootGate (sample stagedLines save)

def code (p accept skip : Nat) : List Code :=
  WordBootGate.gateCode p (p+4) skip ++ WordBootGate.prepCode ++
    WordBootPrimaryCPU.code (p+8) accept skip

structure Layout (pr : List Code) (p accept skip : Nat) : Prop where
  gate : WordBootGate.Gate pr p (p+4) skip
  load : WordBootGate.Primer pr (p+4)
  price : WordBootPrimaryCPU.Placed pr (p+8) accept skip

theorem embedded (before body after : List Code) (j : Nat) (m : j<body.length) :
    (before++body++after).getD (before.length+j) (.ordinary .abort) =
      body.getD j (.ordinary .abort) := by
  rw [List.append_assoc]
  simp only [List.getD,List.getElem?_append_right (by omega : before.length≤before.length+j)]
  rw [show before.length+j-before.length=j by omega,List.getElem?_append_left m]

theorem placed (before after : List Code) (accept skip : Nat) :
    Layout (before++code before.length accept skip++after) before.length accept skip := by
  unfold code
  let p := before.length
  let G := WordBootGate.gateCode p (p+4) skip
  let R := WordBootGate.prepCode
  let B := WordBootPrimaryCPU.code (p+8) accept skip
  change Layout (before++(G++R++B)++after) p accept skip
  have g : G.length=4 := rfl
  have r : R.length=4 := rfl
  have b : B.length=8 := rfl
  refine ⟨⟨?_⟩,⟨?_⟩,⟨?_⟩⟩
  · intro j hj
    change (before++(G++R++B)++after).getD (p+j) (.ordinary .abort) = G.getD j _
    simpa only [List.append_assoc] using embedded before G (R++B++after) j (by omega)
  · intro j hj
    change (before++(G++R++B)++after).getD (p+4+j) (.ordinary .abort) = R.getD j _
    have e : (before++G).length+j=p+4+j := by simp only [List.length_append,g,p]
    rw [←e]
    simpa only [List.append_assoc] using embedded (before++G) R (B++after) j (by omega)
  · intro j hj
    change (before++(G++R++B)++after).getD (p+8+j) (.ordinary .abort) = B.getD j _
    have e : (before++G++R).length+j=p+8+j := by simp only [List.length_append,g,r,p]
    rw [←e]
    simpa only [List.append_assoc] using embedded (before++G++R) B after j (by omega)

variable {b f : Nat} {F P : Type} [Field F] [DecidableEq F] [IntModule P]
  [LE P] [DecidableLE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {C : Codec F f} {I : InputROM b f} {σ : State b f} {H : File b}
  {pr : List Code} {p accept skip : Nat} {u : Input F P} {sc : Scalars P}
  {x : Ctrl F P}

local instance (i j : Nat) : Decidable (hit u x i j) :=
  inferInstanceAs (Decidable (x.field (loc u i (2*j)) ≠ 0 ∨ x.field (loc u i (2*j+1)) ≠ 0))

theorem old_reg (σ : State b f) (H : File b) :
    ((stagedLines σ H).env .old).val = get H.main .digit (labelAt σ (.reg 2)) 0 0 := by
  unfold stagedLines
  dsimp only
  rw [WordBootGate.sameEnv _ (by decide : Reg.old ≠ .seen)]
  exact WordBootGate.ownEnv _ _ (H.main .digit (idx b (labelAt σ (.reg 2))) (idx b 0) (idx b 0)).property

theorem seen_reg (σ : State b f) (H : File b) :
    ((stagedLines σ H).env .seen).val = get H.main .digit (labelAt σ (.reg 4)) 0 0 := by
  unfold stagedLines
  dsimp only
  exact WordBootGate.ownEnv _ _ (H.main .digit (idx b (labelAt σ (.reg 4))) (idx b 0) (idx b 0)).property

theorem other_reg (σ : State b f) (H : File b) (r : Reg)
    (s : r≠.seen) (o : r≠.old) (w : r≠.width) (l : r≠.labels) :
    ((stagedLines σ H).env r).val = (H.env r).val := by
  unfold stagedLines
  dsimp only
  rw [WordBootGate.sameEnv _ s,WordBootGate.sameEnv _ o,WordBootGate.sameEnv _ w,WordBootGate.sameEnv _ l]

def outcome (b f : Nat) (σ : State b f) (H : File b) (take : Prop) (accept skip : Nat)
    [Decidable take] := Out.step (atPC σ H (if take then accept else skip))

theorem cell (layout : Layout pr p accept skip) (room : Small b (p+15))
    (w : Written sc u x (grand u)) {i j k l : Nat}
    (hi : i<u.m) (hj : j<count u) (hk : k<u.m) (hl : l<count u)
    (li : labelAt σ (.reg 1)=i) (lj : labelAt σ (.reg 2)=j)
    (lk : labelAt σ (.reg 3)=k) (ll : labelAt σ (.reg 4)=l)
    (field11 : sample C σ (.ptr 11)=x.field (loc u i (2*j)))
    (field12 : sample C σ (.ptr 12)=x.field (loc u i (2*j+1)))
    (minus : (H.env .scale).val = -1) (one : (H.env .outer).val = 1)
    {a v : Int} (pa : get H.main .digit j 0 0 = a) (pv : get H.main .digit l 0 0 = v)
    (ab : Fits b (a-v)) (ba : Fits b (v-a))
    (le : a≤v ↔ x.value (slot j)≤x.value (slot l))
    (rev : v≤a ↔ x.value (slot l)≤x.value (slot j)) :
    ∃ q, Run C I pr (atPC σ H p)
      (if hit u x i j then outcome b f σ (stagedLines σ H) (gap u x i j≤gap u x k l) accept skip
        else .step (atPC σ H skip)) q ∧ q≤45 := by
  obtain ⟨g,guard,gfee⟩ := WordBootGate.gate (C:=C) (I:=I) (σ:=σ) (H:=H) layout.gate
    (room.down (by omega : p+3≤p+15))
  rw [field11,field12] at guard
  change Run C I pr (atPC σ H p) (.step (atPC σ H (if hit u x i j then p+4 else skip))) g at guard
  by_cases on : hit u x i j
  · rw [ite_eq_left on] at guard ⊢
    have pre := WordBootGate.prepare (C:=C) (I:=I) (σ:=σ) (H:=H) layout.load
      (room.down (by omega : p+4+3≤p+15))
    obtain ⟨q,t,bound⟩ := WordBootPrimaryCPU.branch_legacy (C:=C) (I:=I) (σ:=σ) (H:=stagedLines σ H)
      layout.price (by simpa only [Nat.add_assoc] using room)
      (by rw [other_reg] <;> first | exact minus | decide)
      (by rw [other_reg] <;> first | exact one | decide)
      w hi hj hk hl a v (by rw [old_reg,lj,pa]) (by rw [seen_reg,ll,pv]) ab ba le rev li lj lk ll
    exact ⟨g+(18+q),guard.append (pre.append t),by omega⟩
  · rw [ite_eq_right on] at guard ⊢
    exact ⟨g,guard,by omega⟩

#print axioms cell
end WordBootCell
