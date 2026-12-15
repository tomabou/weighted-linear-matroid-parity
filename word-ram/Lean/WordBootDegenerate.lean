import WordBootStart
import WordCPUSource

/-! Nonpositive-space and odd-rank exits of the same fixed header. -/
namespace WordBootDegenerate
open WordRAM WordRAM.Native WordRAM.Ordinary ParityCode
open WordBootAuxCPU (atPC inst leAt)
open WordBootLoader (atNative)
open WordBootStart (prog width lower_reg)

variable {b f : Nat} {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [Lean.Grind.IntModule P]
  [LE P] [DecidableLE P] {u : Input F P} {C : Codec F f} {sc : Scalars P}
  {σ : State b f} {I : InputROM b f} {H : File b} {pr : List Code}

omit [DecidableEq F] [LE P] [DecidableLE P] in
theorem cold_eq (w : Nat→Int) :
    cold C (rom b C u w)=atNative C u.start (blank b) := by
  unfold cold atNative lower rom image Input.start
  congr 1
  congr 1
  funext p
  change (if p.val=0 then idx b u.m else if p.val=1 then idx b u.g else idx b 0) =
    idx b (if p.val=0 then u.m else if p.val=1 then u.g else 0)
  split <;> first | rfl | split <;> rfl

theorem decAt {pc a v : Nat} (room : Small b pc)
    (entry : pr.getD pc (.ordinary .abort)=.ordinary (.dec (.reg a) (.reg a)))
    (value : labelAt σ (.reg a)=v) :
    Tick C I pr (atPC σ H pc) (.step (atPC (WordBootCursor.write σ a (v-1)) H (pc+1))) 1 := by
  apply inst room entry (R:=.step _)
  unfold dispatch si socket next go WordBootCursor.write
  simp only [idx_eq room]
  have r : (σ.ix (idx b a)).val = v := value
  rw [r]

theorem count (sc : Scalars P) (tail : List Code) (w : Nat→Int) (room : Small b (width u)) :
    ∃ y, Run C (rom b C u w) (prog tail) (cold C (rom b C u w))
      (.step (atPC (lower b C y) (blank b) 2)) (6*(u.m/2)+2) ∧
      PortController.Counting u y (u.m%2) := by
  let rest := [.ordinary (.le (.reg 0) (.reg 2) 11),.ordinary (.jump 32),.ordinary .yes] ++
    List.replicate 20 (.ordinary .abort) ++ WordBootLoader.ops ++ tail
  obtain ⟨y,q,c,_⟩ := WordBootCount.count (u:=u) (C:=C) (weights:=(rom b C u w).weights)
    (H:=blank b) sc rest room
  have e : atNative C y (blank b)=atPC (lower b C y) (blank b) 2 := by
    simp only [atNative,atPC,lower,go,c.pc]
  refine ⟨y,?_,c⟩
  rw [e,←cold_eq w] at q
  simpa only [rest,prog,WordBootStart.header,List.append_assoc,rom] using q

theorem empty (sc : Scalars P) (tail : List Code) (w : Nat→Int) (room : Small b (max 12 (width u)))
    (empty : u.m=0) :
    Run C (rom b C u w) (prog tail) (cold C (rom b C u w)) (.finish (some [])) 5 := by
  obtain ⟨y,p,c⟩ := count (sc:=sc) (C:=C) tail w (room.down (Nat.le_max_right _ _))
  let I := rom b C u w
  let H := blank b
  let y0 := lower b C y
  have s (j : Nat) (h : j≤12) := room.down (Nat.le_trans h (Nat.le_max_left 12 (width u)))
  have zr : labelAt y0 (.reg 2)=0 := lower_reg c.zero (s 2 (by decide)) small_zero
  have r3 : labelAt y0 (.reg 3)=0 :=
    lower_reg (c.rest.trans (by rw [empty])) (s 3 (by decide)) small_zero
  have r0 : labelAt y0 (.reg 0)=0 := lower_reg (c.height.trans empty) small_zero small_zero
  have q2 := leAt (C:=C) (I:=I) (H:=H) (σ:=y0) (pr:=prog tail) (pc:=2) (a:=3) (c:=2)
    (dest:=9) (s 2 (by decide)) rfl
  rw [zr,r3,ite_eq_left (Nat.le_refl 0)] at q2
  have q9 := leAt (C:=C) (I:=I) (H:=H) (σ:=y0) (pr:=prog tail) (pc:=9) (a:=0) (c:=2)
    (dest:=11) (s 9 (by decide)) rfl
  rw [zr,r0,ite_eq_left (Nat.le_refl 0)] at q9
  have q11 : Tick C I (prog tail) (atPC y0 H 11) (.finish (some [])) 1 := by
    apply inst (s 11 (by decide)) (op:=.yes) (R:=.finish (some [])) rfl
    simp only [dispatch,go,y0,lower,c.empty,List.map_nil]
  have time : 6*(u.m/2)+2=2 := by rw [empty]
  rw [time] at p
  exact p.append (.more q2 (.more q9 (.one q11)))

theorem odd (sc : Scalars P) (tail : List Code) (w : Nat→Int) (room : Small b (max 12 (width u)))
    (odd : u.m%2=1) :
    Run C (rom b C u w) (prog tail) (cold C (rom b C u w)) (.finish none) (6*(u.m/2)+6) := by
  obtain ⟨y,p,c⟩ := count (sc:=sc) (C:=C) tail w (room.down (Nat.le_max_right _ _))
  let I := rom b C u w
  let H := blank b
  let y0 := lower b C y
  have s (j : Nat) (h : j≤12) := room.down (Nat.le_trans h (Nat.le_max_left 12 (width u)))
  have zr : labelAt y0 (.reg 2)=0 := lower_reg c.zero (s 2 (by decide)) small_zero
  have r3 : labelAt y0 (.reg 3)=1 :=
    lower_reg (c.rest.trans odd) (s 3 (by decide)) (s 1 (by decide))
  have q2 := leAt (C:=C) (I:=I) (H:=H) (σ:=y0) (pr:=prog tail) (pc:=2) (a:=3) (c:=2)
    (dest:=9) (s 2 (by decide)) rfl
  rw [zr,r3,ite_eq_right (by decide : ¬1≤0)] at q2
  have q3 := decAt (C:=C) (I:=I) (H:=H) (σ:=y0) (pr:=prog tail) (pc:=3) (a:=3)
    (s 3 (by decide)) rfl r3
  let z := WordBootCursor.write y0 3 0
  have s3 : labelAt z (.reg 3)=0 := WordBootCursor.write_read _ _ small_zero
  have s2 : labelAt z (.reg 2)=0 :=
    (WordBootCursor.write_other _ 0 (s 3 (by decide)) (s 2 (by decide)) (by decide)).trans zr
  have q4 := leAt (C:=C) (I:=I) (H:=H) (σ:=z) (pr:=prog tail) (pc:=4) (a:=3) (c:=2)
    (dest:=8) (s 4 (by decide)) rfl
  rw [s2,s3,ite_eq_left (Nat.le_refl 0)] at q4
  have q8 : Tick C I (prog tail) (atPC z H 8) (.finish none) 1 :=
    inst (s 8 (by decide)) (op:=.no) (R:=.finish none) rfl rfl
  exact p.append (.more q2 (.more q3 (.more q4 (.one q8))))

#print axioms empty
#print axioms odd
end WordBootDegenerate
