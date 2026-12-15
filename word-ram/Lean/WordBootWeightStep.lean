import WordBootWeightAbs

/-! One real input weight read. The same row receives the signed word,
and the running mass receives its absolute value. -/
namespace WordBootWeightStep
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary ParityCode
open WordBootAuxCPU (atPC)
open WordBootGate (save sameEnv ownEnv)

def storeLine : Cmd := .store .digit (.reg .labels) .zero .zero (.reg .old)

def code (p : Nat) : List Code :=
  [.loadWeight .old (.reg 2)] ++ WordBootWeightAbs.code (p+1) ++
    [.capture .labels (.reg 2),.execute false storeLine]

structure Placed (pr : List Code) (p : Nat) : Prop where
  load : pr.getD p (.ordinary .abort) = .loadWeight .old (.reg 2)
  sum : WordBootWeightAbs.Placed pr (p+1)
  capture : pr.getD (p+6) (.ordinary .abort) = .capture .labels (.reg 2)
  store : pr.getD (p+7) (.ordinary .abort) = .execute false storeLine

variable {b f : Nat} {F : Type} [Field F] [DecidableEq F]
  {C : Codec F f} {I : InputROM b f} {σ : State b f} {H : File b}
  {pr : List Code} {p : Nat}

def raw (I : InputROM b f) (σ : State b f) : Int :=
  (I.weights (σ.ix (socket σ (.reg 2)))).val

def state (I : InputROM b f) (σ : State b f) (H : File b) (mass : Int) : File b :=
  let z := raw I σ
  let j := labelAt σ (.reg 2)
  let B := save (save (save (save H .old z) .seen z.natAbs) .hit (mass+z.natAbs)) .labels j
  { B with main := put H.main .digit j 0 0 z }

theorem weightAt {pc : Nat} (room : Small b pc)
    (entry : pr.getD pc (.ordinary .abort) = .loadWeight .old (.reg 2))
    (inside : labelAt σ (.reg 2)<I.data.g.val) :
    Tick C I pr (atPC σ H pc) (.step (atPC σ (save H .old (raw I σ)) (pc+1))) 4 := by
  unfold Tick Native.fetch atPC
  change Do C I (go σ pc) H (pr.getD (idx b pc).val _) _ _
  rw [idx_eq room,entry]
  have e : onward (go σ pc) {H with env := WordRAM.bind H.env .old (raw I σ)} =
      .step ⟨go σ (pc+1),save H .old (raw I σ)⟩ := by
    simp only [onward,next,go,save,idx_eq room]
  rw [←e]
  exact .weight _ inside

theorem storeAt {pc j : Nat} {z : Int} (room : Small b pc)
    (entry : pr.getD pc (.ordinary .abort) = .execute false storeLine)
    (slot : atReg H.env .labels j) (price : atReg H.env .old z) :
    Tick C I pr (atPC σ H pc)
      (.step (atPC σ {H with main:=put H.main .digit j 0 0 z} (pc+1))) 6 := by
  unfold Tick Native.fetch atPC
  change Do C I (go σ pc) H (pr.getD (idx b pc).val _) _ _
  rw [idx_eq room,entry]
  have e : onward (go σ pc) (H.save false (put H.main .digit j 0 0 z)) =
      .step ⟨go σ (pc+1),{H with main:=put H.main .digit j 0 0 z}⟩ := by
    simp only [onward,next,go,File.save,idx_eq room]
    rfl
  rw [←e]
  exact .execute (.store (var_read slot) zero_read zero_read (var_read price))

theorem lap (layout : Placed pr p) (room : Small b (p+7))
    (inside : labelAt σ (.reg 2)<I.data.g.val) {mass : Int}
    (sum : atReg H.env .hit mass) (one : atReg H.env .outer 1)
    (neg : atReg H.env .scale (-1)) (fit : Fits b (mass+(raw I σ).natAbs)) :
    ∃ q, Run C I pr (atPC σ H p) (.step (atPC σ (state I σ H mass) (p+8))) q ∧
      q≤29 := by
  let z := raw I σ
  let j := labelAt σ (.reg 2)
  let A := save H .old z
  let B := save (save A .seen z.natAbs) .hit (mass+z.natAbs)
  let D := save B .labels j
  have r (k : Nat) (hk : k≤7) : Small b (p+k) := room.down (by omega)
  have t0 := weightAt (C:=C) (I:=I) (H:=H) (σ:=σ)
    (room.down (show p≤p+7 by omega)) layout.load inside
  have zfit : Fits b z := (I.weights (σ.ix (socket σ (.reg 2)))).property
  have zp : atReg A.env .old z := ownEnv _ _ zfit
  have sm : atReg A.env .hit mass :=
    (sameEnv H (by decide : Reg.hit ≠ .old) _).trans sum
  have o : atReg A.env .outer 1 :=
    (sameEnv H (by decide : Reg.outer ≠ .old) _).trans one
  have n : atReg A.env .scale (-1) :=
    (sameEnv H (by decide : Reg.scale ≠ .old) _).trans neg
  obtain ⟨q,ts,fee⟩ := WordBootWeightAbs.accumulate (C:=C) (I:=I) (σ:=σ) (H:=A)
    layout.sum (r 5 (by decide)) zp sm o n fit
  have tc := WordBootGate.captureAt (C:=C) (I:=I) (σ:=σ) (H:=B) (dst:=.labels) (a:=.reg 2)
    (r 6 (by decide)) layout.capture
  have label : atReg D.env .labels j := ownEnv _ _ (WordBootGate.captured σ (.reg 2))
  have old : atReg D.env .old z := by
    unfold D B atReg
    rw [sameEnv _ (by decide : Reg.old ≠ .labels),sameEnv _ (by decide : Reg.old ≠ .hit),
      sameEnv _ (by decide : Reg.old ≠ .seen)]
    exact zp
  have tw := storeAt (C:=C) (I:=I) (σ:=σ) (H:=D) room layout.store label old
  exact ⟨4+(q+(3+6)),.more t0 (ts.append (.more tc (.one tw))),by omega⟩

#print axioms lap
end WordBootWeightStep
