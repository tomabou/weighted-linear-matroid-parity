import WordLowSeedStage
namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {P F : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} 
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}



namespace Seed.Gate.Serial.Attach
open PortController (span totalColumns loc)
open WordBootAuxCPU (atPC)
open WordBootGate (sample save)
open WordBootCursor (write write_read write_other)
open WordBootWinner (WinnerAt)
open ParityPriceDigits (count)
variable {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {file : File b} {code : List Code}
    {p q B : Nat} {x : Ctrl F P} {T : TensorBlocks.Table} {d : PortPivot.Bid}

open WordBootGate (sameEnv ownEnv captureAt)
theorem compute {dst : Reg} {e : Expr} (room : Small b p)
    (entry : code.getD p (.ordinary .abort)=.compute false dst e)
    (eval : Eval file.main file.env e v q) (fit : Fits b v) :
    Tick C I code (atPC σ file p) (.step (atPC σ (save file dst v) (p+1))) (q+2) := by
  unfold Tick Native.fetch atPC
  change Do C I (go σ p) file (code.getD (idx b p).val _) _ _
  rw [idx_eq room,entry]
  have e₀:=Do.compute (C:=C) (I:=I) (σ:=go σ p) (H:=file) (dst:=dst) (lane:=false) eval fit
  simpa only [onward,Ordinary.next,go,idx_eq room,save] using e₀

theorem larger (even : u.m%2=0) (room : Small b ((u.m+1)*span u+2)) :
    Small b (span u+1) ∧ Small b (grand u+1) := by
  rw [Nat.succ_mul] at room
  have :=totalColumns u even
  exact ⟨room.down (by omega),room.down (by omega)⟩

theorem start (front back : List Code) (cap : Small b (front.length+9))
    (reg : Small b 66) (even : u.m%2=0) (room : Small b ((u.m+1)*span u+2))
    (h₀ : labelAt σ (.reg 0)=u.m) (h₄ : labelAt σ (.reg 4)=ParityPriceDigits.count u)
    (h₆ : labelAt σ (.reg 6)=k)
    (a : labelAt σ (.reg 30)=d.line) (z : labelAt σ (.reg 31)=d.top)
    (w : labelAt σ (.reg 32)=d.mate) :
    ∃ out,Run C I (front++enter++back) (atPC σ file front.length)
      (.step (atPC (WordBootCursor.write σ 40 k) out (front.length+10))) 36 ∧
      ABI u d out.env ∧ out.main=file.main ∧ out.aux=file.aux := by
  have src (j : Nat) (hj : j<10) := WordBootCell.embedded front enter back j (show j<10 from hj)
  have pc (j : Nat) (hj : j<10) : Small b (front.length+j) :=cap.down (by omega)
  have pos : Fits b 1 := reg.down (by decide)
  have neg : Fits b (-1) := reg.down (by decide)
  let A:=save file .labels 1
  let B:=save A .scale (-1)
  let D:=save B .seen (labelAt σ (.reg 30))
  let E:=save D .hit (labelAt σ (.reg 31))
  let G:=save E .blk (labelAt σ (.reg 32))
  let H:=save G .width (labelAt σ (.reg 4))
  let J:=save H .blocks (labelAt σ (.reg 0))
  let K:=save J .inner (grand u+1:Nat)
  let L:=save K .ti (span u+1:Nat)
  have t0 := WordBootWeightInit.litAt (C:=C) (I:=I) (σ:=σ) (H:=file) (dst:=.labels)
    (pc 0 (by decide)) (src 0 (by decide)) pos
  have t1 := WordBootWeightInit.litAt (C:=C) (I:=I) (σ:=σ) (H:=A) (dst:=.scale)
    (pc 1 (by decide)) (src 1 (by decide)) neg
  have t2 :=captureAt (C:=C) (I:=I) (σ:=σ) (H:=B) (dst:=.seen) (a:=.reg 30) (pc 2 (by decide)) (src 2 (by decide))
  have t3 :=captureAt (C:=C) (I:=I) (σ:=σ) (H:=D) (dst:=.hit) (a:=.reg 31) (pc 3 (by decide)) (src 3 (by decide))
  have t4 :=captureAt (C:=C) (I:=I) (σ:=σ) (H:=E) (dst:=.blk) (a:=.reg 32) (pc 4 (by decide)) (src 4 (by decide))
  have t5 :=captureAt (C:=C) (I:=I) (σ:=σ) (H:=G) (dst:=.width) (a:=.reg 4) (pc 5 (by decide)) (src 5 (by decide))
  have t6 :=captureAt (C:=C) (I:=I) (σ:=σ) (H:=H) (dst:=.blocks) (a:=.reg 0) (pc 6 (by decide)) (src 6 (by decide))
  have base (T : File b) (v : atReg T.env .width (ParityPriceDigits.count u))
      (j : atReg T.env .blocks u.m) : Eval T.main T.env width (grand u) 3 := by
    have e :=nat_fits ((larger even room).2.down (show grand u≤grand u+1 by omega))
    unfold grand at *
    rw [Int.natCast_add] at e ⊢
    exact .add (var_read v) (var_read j) e
  have iw : atReg J.env .width (ParityPriceDigits.count u) := by
    rw [←h₄];exact one_saved (one_bound (σ.ix _).isLt) (by decide)
  have ib : atReg J.env .blocks u.m := by rw [←h₀];exact one_bound (σ.ix _).isLt
  have jo : atReg J.env .labels 1 := by
    unfold J H G E D B A atReg
    repeat rw [sameEnv _ (by decide)]
    exact ownEnv _ _ pos
  have ev : Eval J.main J.env (.add width (.reg .labels)) (grand u+1:Nat) 5 := by
    have e :=nat_fits (larger even room).2
    simp only [Int.natCast_add,Int.natCast_one] at e ⊢
    exact .add (base _ iw ib) (var_read jo) e
  have iw' : atReg K.env .width (ParityPriceDigits.count u) := one_saved iw (by decide)
  have ib' : atReg K.env .blocks u.m := one_saved ib (by decide)
  have ev' : Eval K.main K.env (.add (.add width width) (.reg .labels)) (span u+1:Nat) 9 := by
    have e :=nat_fits (larger even room).1
    have l :=nat_fits ((larger even room).1.down (show span u≤span u+1 by omega))
    have eq : span u=grand u+grand u:=by have :=totalColumns u even;omega
    simp only [eq,Int.natCast_add,Int.natCast_one] at e l ⊢
    exact .add (.add (base _ iw' ib') (base _ iw' ib') l) (var_read (one_saved jo (by decide))) e
  have t7:=compute (C:=C) (I:=I) (σ:=σ) (file:=J) (dst:=.inner) (pc 7 (by decide))
    (src 7 (by decide)) ev (nat_fits (larger even room).2)
  have t8:=compute (C:=C) (I:=I) (σ:=σ) (file:=K) (dst:=.ti) (pc 8 (by decide))
    (src 8 (by decide)) ev' (nat_fits (larger even room).1)
  have t9:=WordBootScanInit.movAt (C:=C) (I:=I) (σ:=σ) (H:=L) (r:=40) (a:=6)
    (pc 9 (by decide)) (src 9 (by decide)) h₆
  refine ⟨L,.more t0 (.more t1 (.more t2 (.more t3 (.more t4 (.more t5 (.more t6 (.more t7
    (.more t8 (.one t9))))))))),⟨⟨⟨?_,?_,reg⟩,one_bound (larger even room).1,
      one_saved (one_bound (larger even room).2) (by decide)⟩,?_,?_,?_,
      one_saved iw' (by decide),one_saved ib' (by decide)⟩,rfl,rfl⟩
  all_goals
    unfold atReg
    simp only [L,K,J,H,G,E,D,B,A]
    repeat rw [sameEnv _ (by decide)]
    first
    | exact ownEnv _ _ pos
    | exact ownEnv _ _ neg
    | rw [ownEnv _ _ (WordBootGate.captured _ _),a]
    | rw [ownEnv _ _ (WordBootGate.captured _ _),z]
    | rw [ownEnv _ _ (WordBootGate.captured _ _),w]

#print axioms start

end Seed.Gate.Serial.Attach
end WordRAM.Native.Low32

