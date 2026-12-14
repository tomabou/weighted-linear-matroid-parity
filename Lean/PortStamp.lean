import PortPrice

/-!
Construct price pairs in the ordinary price bank of the same interpreter.
The loops know g, g+m/2 and m. No pair count, weight bound, or perturbation
is passed as data independent of the original input.
-/
namespace PortController
open Lean.Grind ParityCode ParityMachine ParityRectRun
open SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open ParityPrice (Lex tag)
open ParityPriceDigits (count)
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000

def priceCode (tail : Program) : Program :=
  [.lit (.reg 11) 0,                       -- 63: pair index
   .lit (.reg 12) 16,                      -- 64: first free price address
   .addW (.reg 7) (.reg 3) (.reg 2),        -- 65: first tag
   .mov (.reg 13) (.reg 0),                -- 66: number of launch pairs left
   .le (.reg 1) (.reg 11) 70,              -- 67
   .weight (.reg 8) (.reg 11),             -- 68: input
   .jump 76,
   .le (.reg 4) (.reg 11) 73,              -- 70
   .addW (.reg 8) (.reg 5) (.reg 2),        -- 71: penalty
   .jump 76,
   .le (.reg 13) (.reg 2) 87,              -- 73: all done
   .dec (.reg 13) (.reg 13),
   .addW (.reg 8) (.reg 6) (.reg 2),        -- 75: launch
   .half (.ptr 12) (.reg 8),               -- 76: half main price
   .inc (.reg 12) (.reg 12),
   .half (.ptr 12) (.reg 7),               -- 78: half tag
   .inc (.reg 12) (.reg 12),
   .addW (.reg 7) (.reg 7) (.reg 7),        -- 80..84: five doublings
   .addW (.reg 7) (.reg 7) (.reg 7),
   .addW (.reg 7) (.reg 7) (.reg 7),
   .addW (.reg 7) (.reg 7) (.reg 7),
   .addW (.reg 7) (.reg 7) (.reg 7),
   .inc (.reg 11) (.reg 11),
   .jump 67] ++ tail                       -- 86

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable (tail : Program) (sc : Scalars P) {u : Input F P} {x : Ctrl F P} {i : Nat}

abbrev runS (u : Input F P) := runL (priceCode tail) sc u

def Resident (u : Input F P) (x : Ctrl F P) := Loaded sc u {x with pc := 63}

omit [DecidableEq F] in
theorem Resident.keep {sc : Scalars P} (h : Resident sc u x) {y : Ctrl F P}
    (h0 : y.index 0 = x.index 0) (h1 : y.index 1 = x.index 1)
    (h2 : y.index 2 = x.index 2) (h4 : y.index 4 = x.index 4)
    (h6 : y.index 6 = x.index 6) (hv : ∀ j ≤ 6, y.value j = x.value j)
    (hf : y.field = x.field) (hr : y.result = x.result) : Resident sc u y := by
  refine ⟨rfl, ?_, h6.trans h.endPtr, ?_,h.partition,h.basis,?_⟩
  · exact ⟨rfl,h0.trans h.frame.height,h1.trans h.frame.width,h2.trans h.frame.zero,
      h4.trans h.frame.count,(hv 0 (by decide)).trans h.frame.radius,
      (hv 2 (by decide)).trans h.frame.zeroW,(hv 3 (by decide)).trans h.frame.unitW,
      (hv 4 (by decide)).trans h.frame.large,(hv 5 (by decide)).trans h.frame.high,
      (hv 6 (by decide)).trans h.frame.low,fun _ => rfl,hr.trans h.frame.empty⟩
  · change Fill u y.field u.m 0
    rw [hf]
    exact h.data
  · change Represents _ _ _ _ _ _ (reindex u y.field) _
    rw [hf]
    exact h.represented

structure Stamp (u : Input F P) (x : Ctrl F P) (i r p : Nat) : Prop where
  pc : x.pc = p
  mem : Resident sc u x
  pos : x.index 11 = i
  ptr : x.index 12 = slot i
  rem : x.index 13 = u.m - (r - count u)
  power : x.value 7 = tag sc i
  prev : Written sc u x i

theorem priceStart (h : Loaded sc u x) :
    ∃ y, Segment (runS tail sc u) x y 4 ∧ Stamp sc u y 0 0 67 := by
  let a := idx x 64 11 0
  let b := idx a 65 12 16
  let c := val b 66 7 sc.unitW
  let d := idx c 67 13 u.m
  have v3 : x.value 3 = sc.unitW := h.frame.unitW
  have v2 : x.value 2 = 0 := h.frame.zeroW
  have hm : x.index 0 = u.m := h.frame.height
  have h₁ : runS tail sc u x = .step a := by
    simp [runS,runL,step,code,program,loader,priceCode,List.getD,decode,Adr.atReg,h.pc,a,idx]
  have h₂ : runS tail sc u a = .step b := by
    simp [runS,runL,step,code,program,loader,priceCode,List.getD,decode,Adr.atReg,a,b,idx]
  have h₃ : runS tail sc u b = .step c := by
    simp [runS,runL,step,code,program,loader,priceCode,List.getD,decode,Adr.atReg,a,b,c,
          idx,val,v3,v2,AddCommMonoid.add_zero]
  have h₄ : runS tail sc u c = .step d := by
    simp [runS,runL,step,code,program,loader,priceCode,List.getD,decode,Adr.atReg,a,b,c,d,
          idx,val,ParityMachine.put,hm]
  have reside : Resident sc u x := by
    unfold Resident
    rw [← h.pc]
    exact h
  refine ⟨d,.go h₁ (.go h₂ (.go h₃ (.go h₄ (.stay _)))),rfl,
    reside.keep rfl rfl rfl rfl rfl ?_ rfl rfl,rfl,rfl,?_,?_,?_⟩
  · intro j hj
    change (ParityMachine.put x.value 7 sc.unitW) j = _
    exact ite_eq_right (by omega)
  · change u.m = _
    omega
  · change sc.unitW = tag sc 0
    rw [tag,Int.pow_zero,IntModule.one_zsmul]
  · intro j hj
    omega

omit [DecidableEq F] in
theorem Stamp.next {sc : Scalars P} (h : Stamp sc u x i i 67) {y : Ctrl F P}
    (hp : y.pc = 76) (h0 : y.index 0 = x.index 0) (h1 : y.index 1 = x.index 1)
    (h2 : y.index 2 = x.index 2) (h4 : y.index 4 = x.index 4)
    (h6 : y.index 6 = x.index 6) (h11 : y.index 11 = i) (h12 : y.index 12 = slot i)
    (h13 : y.index 13 = u.m - (i+1-count u))
    (hv : ∀ j, j ≠ 8 → y.value j = x.value j) (hf : y.field = x.field)
    (hr : y.result = x.result) : Stamp sc u y i (i+1) 76 := by
  refine ⟨hp,h.mem.keep h0 h1 h2 h4 h6 (fun j hj => hv j (by omega)) hf hr,h11,h12,h13,
    (hv 7 (by decide)).trans h.power,?_⟩
  intro j hj
  rw [hv _ (by unfold slot; omega),hv _ (by unfold slot; omega)]
  exact h.prev j hj

theorem pickQuote (h : Stamp sc u x i i 67) (hi : i < grand u) :
    ∃ y t, Segment (runS tail sc u) x y t ∧ t ≤ 5 ∧ Stamp sc u y i (i+1) 76 ∧
      y.value 8 = quote sc u i := by
  have hg : x.index 1 = u.g := h.mem.frame.width
  have hc : x.index 4 = count u := h.mem.frame.count
  have h0 : x.index 2 = 0 := h.mem.frame.zero
  have w0 : x.value 2 = 0 := h.mem.frame.zeroW
  have prev : ∀ j, j ≠ 8 → ParityMachine.put x.value 8 (quote sc u i) j = x.value j :=
    fun _ ne => ite_eq_right ne
  by_cases small : i < u.g
  · let a := jump x 68
    let b := val a 69 8 (quote sc u i)
    let c := jump b 76
    have h₁ : runS tail sc u x = .step a := by
      simp [runS,runL,step,code,program,loader,priceCode,List.getD,decode,Adr.atReg,h.pc,a,jump,
        h.pos,hg,Nat.not_le.mpr small]
    have h₂ : runS tail sc u a = .step b := by
      simp [runS,runL,step,code,program,loader,priceCode,List.getD,decode,Adr.atReg,a,b,jump,
        val,h.pos,quote,small]
    have h₃ : runS tail sc u b = .step c := by
      simp [runS,runL,step,code,program,loader,priceCode,List.getD,decode,b,c,jump,val]
    refine ⟨c,3,.go h₁ (.go h₂ (.go h₃ (.stay _))),by decide,
      h.next rfl rfl rfl rfl rfl rfl h.pos h.ptr ?_ prev rfl rfl,rfl⟩
    change x.index 13 = _
    rw [h.rem]
    unfold count
    omega
  · let a := jump x 70
    have h₁ : runS tail sc u x = .step a := by
      simp [runS,runL,step,code,program,loader,priceCode,List.getD,decode,Adr.atReg,h.pc,a,jump,
        h.pos,hg,Nat.le_of_not_lt small]
    by_cases med : i < count u
    · let b := jump a 71
      let c := val b 72 8 (quote sc u i)
      let d := jump c 76
      have hi' : x.value 5 = penalty u sc := h.mem.frame.high
      have h₂ : runS tail sc u a = .step b := by
        simp [runS,runL,step,code,program,loader,priceCode,List.getD,decode,Adr.atReg,a,b,jump,
          h.pos,hc,Nat.not_le.mpr med]
      have h₃ : runS tail sc u b = .step c := by
        simp [runS,runL,step,code,program,loader,priceCode,List.getD,decode,Adr.atReg,a,b,c,jump,
          val,hi',w0,quote,small,med,AddCommMonoid.add_zero]
      have h₄ : runS tail sc u c = .step d := by
        simp [runS,runL,step,code,program,loader,priceCode,List.getD,decode,c,d,jump,val]
      refine ⟨d,4,.go h₁ (.go h₂ (.go h₃ (.go h₄ (.stay _)))),by decide,
        h.next rfl rfl rfl rfl rfl rfl h.pos h.ptr ?_ prev rfl rfl,rfl⟩
      change x.index 13 = _
      rw [h.rem]
      omega
    · let b := jump a 73
      let c := jump b 74
      let d := idx c 75 13 (x.index 13 - 1)
      let e := val d 76 8 (quote sc u i)
      have more : ¬ x.index 13 ≤ 0 := by
        rw [h.rem]
        unfold grand at hi
        omega
      have low : x.value 6 = -(height u sc + height u sc) := h.mem.frame.low
      have h₂ : runS tail sc u a = .step b := by
        simp [runS,runL,step,code,program,loader,priceCode,List.getD,decode,Adr.atReg,a,b,jump,
          h.pos,hc,Nat.le_of_not_lt med]
      have h₃ : runS tail sc u b = .step c := by
        simp [runS,runL,step,code,program,loader,priceCode,List.getD,decode,Adr.atReg,a,b,c,jump,h0,more]
      have h₄ : runS tail sc u c = .step d := by
        simp [runS,runL,step,code,program,loader,priceCode,List.getD,decode,Adr.atReg,a,b,c,d,jump,idx]
      have h₅ : runS tail sc u d = .step e := by
        simp [runS,runL,step,code,program,loader,priceCode,List.getD,decode,Adr.atReg,a,b,c,d,e,jump,
          idx,val,low,w0,quote,small,med,AddCommMonoid.add_zero]
      refine ⟨e,5,.go h₁ (.go h₂ (.go h₃ (.go h₄ (.go h₅ (.stay _))))),by decide,
        h.next rfl rfl rfl rfl rfl rfl h.pos h.ptr ?_ prev rfl rfl,rfl⟩
      change x.index 13-1 = _
      rw [h.rem]
      omega

#print axioms priceStart
#print axioms pickQuote
end PortController

