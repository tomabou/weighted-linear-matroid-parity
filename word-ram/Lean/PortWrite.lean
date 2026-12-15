import PortStamp

namespace PortController
open Lean.Grind ParityCode ParityMachine ParityRectRun
open SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open ParityPrice (Lex tag)
open ParityPriceDigits (count)
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable (tail : Program) (sc : Scalars P) {u : Input F P} {x : Ctrl F P} {i : Nat}

/-- Five additions, one price register. -/
theorem doubleFive (pc : x.pc = 80) :
    ∃ y, Segment (runS tail sc u) x y 5 ∧ y.pc = 85 ∧ y.index = x.index ∧
      y.field = x.field ∧ y.result = x.result ∧
      (∀ j, j ≠ 7 → y.value j = x.value j) ∧ y.value 7 = times32 (x.value 7) := by
  let a := val x 81 7 (twice (x.value 7))
  let b := val a 82 7 (twice (a.value 7))
  let c := val b 83 7 (twice (b.value 7))
  let d := val c 84 7 (twice (c.value 7))
  let e := val d 85 7 (twice (d.value 7))
  have h₁ : runS tail sc u x = .step a := by
    simp [runS,runL,step,code,program,loader,priceCode,List.getD,decode,Adr.atReg,pc,a,val,twice]
  have h₂ : runS tail sc u a = .step b := by
    simp [runS,runL,step,code,program,loader,priceCode,List.getD,decode,Adr.atReg,a,b,val,twice]
  have h₃ : runS tail sc u b = .step c := by
    simp [runS,runL,step,code,program,loader,priceCode,List.getD,decode,Adr.atReg,b,c,val,twice]
  have h₄ : runS tail sc u c = .step d := by
    simp [runS,runL,step,code,program,loader,priceCode,List.getD,decode,Adr.atReg,c,d,val,twice]
  have h₅ : runS tail sc u d = .step e := by
    simp [runS,runL,step,code,program,loader,priceCode,List.getD,decode,Adr.atReg,d,e,val,twice]
  refine ⟨e,.go h₁ (.go h₂ (.go h₃ (.go h₄ (.go h₅ (.stay _))))),
          rfl,rfl,rfl,rfl,?_,rfl⟩
  intro j hj
  simp [a,b,c,d,e,val,ParityMachine.put,hj]

theorem storePrice (h : Stamp sc u x i (i+1) 76) (v : x.value 8 = quote sc u i) :
    ∃ y, Segment (runS tail sc u) x y 11 ∧ Stamp sc u y (i+1) (i+1) 67 := by
  let a := val x 77 (slot i) (sc.half (quote sc u i))
  let b := idx a 78 12 (slot i+1)
  let c := val b 79 (slot i+1) (sc.half (tag sc i))
  let d := idx c 80 12 (slot (i+1))
  have ne : 7 ≠ slot i := by unfold slot; omega
  have h₁ : runS tail sc u x = .step a := by
    simp [runS,runL,step,code,program,loader,priceCode,List.getD,decode,Adr.atReg,h.pc,h.ptr,v,a,val]
  have h₂ : runS tail sc u a = .step b := by
    simp [runS,runL,step,code,program,loader,priceCode,List.getD,decode,Adr.atReg,a,b,idx,val,h.ptr]
  have h₃ : runS tail sc u b = .step c := by
    simp [runS,runL,step,code,program,loader,priceCode,List.getD,decode,Adr.atReg,a,b,c,
          idx,val,ParityMachine.put,ne,h.power]
  have h₄ : runS tail sc u c = .step d := by
    simp [runS,runL,step,code,program,loader,priceCode,List.getD,decode,Adr.atReg,b,c,d,
          idx,val,ParityMachine.put,show slot i+1+1=slot (i+1) by unfold slot; omega]
  obtain ⟨e,s,hpc,hix,hf,hr,hv,hpow⟩ := doubleFive tail sc (u:=u) (x:=d) rfl
  let f := idx e 86 11 (i+1)
  let y := jump f 67
  have eleven : e.index 11 = i := (congrFun hix 11).trans h.pos
  have h₅ : runS tail sc u e = .step f := by
    simp [runS,runL,step,code,program,loader,priceCode,List.getD,decode,Adr.atReg,hpc,f,idx,eleven]
  have h₆ : runS tail sc u f = .step y := by
    simp [runS,runL,step,code,program,loader,priceCode,List.getD,decode,f,y,idx,jump]
  have dv (j : Nat) (a' : j ≠ slot i) (b' : j ≠ slot i+1) : d.value j = x.value j := by
    simp [a,b,c,d,val,idx,ParityMachine.put,a',b']
  have early (j : Nat) (hj : j ≤ 6) : y.value j = x.value j :=
    (hv j (by omega)).trans (dv j (by unfold slot; omega) (by unfold slot; omega))
  refine ⟨y,.go h₁ (.go h₂ (.go h₃ (.go h₄ (join s (.go h₅ (.go h₆ (.stay _))))))),
    rfl,h.mem.keep (congrFun hix 0) (congrFun hix 1) (congrFun hix 2)
      (congrFun hix 4) (congrFun hix 6) early hf hr,rfl,congrFun hix 12,
      (congrFun hix 13).trans h.rem,?_,?_⟩
  · change e.value 7 = _
    rw [hpow,dv 7 ne (by unfold slot; omega),h.power,nextTag]
  · intro j hj
    change e.value (slot j) = _ ∧ e.value (slot j+1) = _
    rw [hv _ (by unfold slot; omega), hv _ (by unfold slot; omega)]
    by_cases same : j=i
    · subst j
      simp [a,b,c,d,idx,val,ParityMachine.put]
    · rw [dv _ (by unfold slot; omega) (by unfold slot; omega),
          dv _ (by unfold slot; omega) (by unfold slot; omega)]
      exact h.prev _ (by omega)

theorem finalPrice (h : Stamp sc u x (grand u) (grand u) 67) :
    ∃ y, Segment (runS tail sc u) x y 3 ∧ y.pc = 87 ∧
      Resident sc u y ∧ Written sc u y (grand u) := by
  let a := jump x 70
  let b := jump a 73
  let c := jump b 87
  have g : x.index 1 ≤ x.index 11 := by
    have w : x.index 1 = u.g := h.mem.frame.width
    rw [h.pos,w]
    unfold grand count
    omega
  have p : x.index 4 ≤ x.index 11 := by
    have w : x.index 4 = count u := h.mem.frame.count
    rw [h.pos,w]
    unfold grand
    omega
  have r : x.index 13 ≤ x.index 2 := by
    rw [h.rem]
    unfold grand
    omega
  have h₁ : runS tail sc u x = .step a := by
    simp [runS,runL,step,code,program,loader,priceCode,List.getD,decode,Adr.atReg,h.pc,g,a,jump]
  have h₂ : runS tail sc u a = .step b := by
    simp [runS,runL,step,code,program,loader,priceCode,List.getD,decode,Adr.atReg,p,a,b,jump]
  have h₃ : runS tail sc u b = .step c := by
    simp [runS,runL,step,code,program,loader,priceCode,List.getD,decode,Adr.atReg,r,a,b,c,jump]
  exact ⟨_,.go h₁ (.go h₂ (.go h₃ (.stay _))),rfl,h.mem,h.prev⟩

theorem allPrices (h : Stamp sc u x i i 67) (k : Nat) (hk : i+k = grand u) :
    ∃ y t, Segment (runS tail sc u) x y t ∧ t ≤ 16*k+3 ∧ y.pc = 87 ∧
      Resident sc u y ∧ Written sc u y (grand u) := by
  induction k generalizing i x with
  | zero =>
    rw [Nat.add_zero] at hk
    subst i
    obtain ⟨a,s,ha⟩ := finalPrice tail sc h
    exact ⟨a,_,s,by omega,ha⟩
  | succ k ih =>
    obtain ⟨a,t,p,ht,ha,v⟩ := pickQuote tail sc h (by omega)
    obtain ⟨b,q,hb⟩ := storePrice tail sc ha v
    obtain ⟨c,s,r,hs,hc⟩ := ih (i:=i+1) hb (by omega)
    exact ⟨_,_,join p (join q r),by omega,hc⟩

#print axioms doubleFive
#print axioms storePrice
#print axioms allPrices
end PortController

