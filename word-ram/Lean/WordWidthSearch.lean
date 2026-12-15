import WordBootPivotBlock
import WordAuditRate

/-! Deterministic word-sized loop computing the square-root block width.
The comparison tests the actual word-sized square, not an oracle. -/
namespace WordWidthSearch
open WordRAM WordRAM.Native WordRAM.Ordinary ParityCode
open WordBootAuxCPU (atPC jumpAt)
open WordBootGate (save ownEnv sameEnv)
open WordBootPrimaryCPU (diff diff_eval branch_at)
open WordAudit (blockWidth)

def square : Expr := .mul (.reg .width) (.reg .width)
def addOne : Expr := .add (.reg .width) (.reg .outer)
def code (p out : Nat) : List Code :=
  [.compute false .hit square, .branch (diff .labels .hit) (.reg .outer) out,
   .compute false .width addOne,.ordinary (.jump p)]

structure Ready (H : File b) (n w : Nat) : Prop where
  size : atReg H.env .labels n
  wide : atReg H.env .width w
  neg : atReg H.env .scale (-1)
  one : atReg H.env .outer 1

theorem block (n j : Nat) (hj : j≤blockWidth n) : n<j*j ↔ j=blockWidth n := by
  by_cases e : j=blockWidth n
  · rw [e]; exact ⟨fun _=>rfl,fun _=>Nat.lt_succ_sqrt n⟩
  · have d : j≤n.sqrt := by unfold blockWidth at hj e; omega
    have v := Nat.le_trans (Nat.mul_le_mul d d) (Nat.sqrt_le n)
    exact ⟨fun h => False.elim (Nat.not_lt_of_ge v h),fun h => False.elim (e h)⟩

variable {b f : Nat} {F : Type} [Lean.Grind.Field F] [DecidableEq F]
  {C : Codec F f} {I : InputROM b f} {σ : State b f} {H : File b}

theorem run (front tail : List Code) (out : Nat) (site : Small b (front.length+3))
    {n w : Nat} (hn : 1≤n) (hw : 1≤w) (limit : w≤blockWidth n)
    (room : Small b (5*n)) (a : Ready H n w) :
    ∃ T q, Run C I (front++code front.length out++tail) (atPC σ H front.length)
      (.step (atPC σ T out)) q ∧ q≤21*(blockWidth n-w)+15 ∧
      Ready T n (blockWidth n) ∧ T.main=H.main ∧ T.aux=H.aux := by
  let p := front.length
  let pr := front++code p out++tail
  let fuel := blockWidth n-w
  have ef : fuel=blockWidth n-w := rfl
  clear_value fuel
  induction fuel using Nat.strongRecOn generalizing w H with
  | ind fuel ih =>
    have sq := (WordAudit.blockDims hn).2.2.2
    have ws : w*w ≤ 4*n := Nat.le_trans (Nat.mul_le_mul limit limit) sq
    have wf : Fits b (w*w : Nat) := nat_fits (room.down (by omega))
    have wr : Fits b (w : Int) := (a.wide ▸ (H.env .width).property)
    have ev : Eval H.main H.env square (w*w : Nat) 3 := by
      rw [Nat.cast_mul]
      exact .mul (var_read a.wide) (var_read a.wide) (by rw [←Nat.cast_mul]; exact wf)
    let J := save H .hit (w*w : Nat)
    have atPCn (j : Nat) (hj : j≤3) : Small b (p+j) := site.down (by omega)
    have entry (j : Nat) (hj : j<4) := WordBootCell.embedded front (code p out) tail j hj
    have t0 := WordBootWeightAbs.compAt (C:=C) (I:=I) (H:=H) (σ:=σ)
      (atPCn 0 (by decide)) (entry 0 (by decide)) ev wf
    have jHit : atReg J.env .hit (w*w : Nat) := ownEnv H .hit wf
    have jNeg : atReg J.env .scale (-1) :=
      (sameEnv H (by decide : Reg.scale ≠ .hit) (w*w : Nat)).trans a.neg
    have jOne : atReg J.env .outer 1 :=
      (sameEnv H (by decide : Reg.outer ≠ .hit) (w*w : Nat)).trans a.one
    have jN : atReg J.env .labels n :=
      (sameEnv H (by decide : Reg.labels ≠ .hit) (w*w : Nat)).trans a.size
    have jW : atReg J.env .width w :=
      (sameEnv H (by decide : Reg.width ≠ .hit) (w*w : Nat)).trans a.wide
    have d : Fits b ((n:Int)-(w*w : Nat)) := by
      unfold Fits Small at *
      omega
    have cmp := diff_eval J.main J.env .labels .hit jNeg (by rw [jN,jHit]; exact d)
    rw [jN,jHit] at cmp
    have t1 := branch_at (C:=C) (I:=I) (H:=J) (σ:=σ) (atPCn 1 (by decide))
      (entry 1 (by decide)) cmp jOne
    by_cases done : w=blockWidth n
    · have yes := (block n w limit).mpr done
      rw [ite_eq_left (by omega : (n:Int)-(w*w : Nat)<0)] at t1
      exact ⟨J,15,.more t0 (.one t1),by omega,done ▸ ⟨jN,jW,jNeg,jOne⟩,rfl,rfl⟩
    · have neu : w+1≤blockWidth n := by omega
      have no : ¬n<w*w := fun h => by have := (block n w limit).mp h; omega
      rw [ite_eq_right (by omega : ¬(n:Int)-(w*w : Nat)<0)] at t1
      have jumpSpace : Fits b (w+1 : Nat) := nat_fits (room.down (by
        have ts := Nat.mul_le_mul neu neu
        have p := Nat.le_mul_of_pos_right (w+1) (show 0<w+1 by omega)
        omega))
      have ve : Eval J.main J.env addOne (w+1 : Nat) 3 := by
        rw [Nat.cast_add,Nat.cast_one]
        exact .add (var_read jW) (var_read jOne) (by simpa only [Nat.cast_add,Nat.cast_one] using jumpSpace)
      have t2 := WordBootWeightAbs.compAt (C:=C) (I:=I) (H:=J) (σ:=σ)
        (atPCn 2 (by decide)) (entry 2 (by decide)) ve jumpSpace
      let B := save J .width (w+1 : Nat)
      have t3 := jumpAt (C:=C) (I:=I) (H:=B) (σ:=σ) site (entry 3 (by decide))
      have b : Ready B n (w+1) :=
        ⟨(sameEnv J (by decide : Reg.labels ≠ .width) _).trans jN,
          ownEnv J .width jumpSpace,(sameEnv J (by decide : Reg.scale ≠ .width) _).trans jNeg,
          (sameEnv J (by decide : Reg.outer ≠ .width) _).trans jOne⟩
      obtain ⟨T,q,run,fee,endAt,one,two⟩ := ih (fuel-1) (by omega) (w:=w+1) (by omega) neu b (by omega)
      exact ⟨T,5+(10+(5+(1+q))),.more t0 (.more t1 (.more t2 (.more t3 run))),by omega,
        endAt,one,two⟩

#print axioms run
end WordWidthSearch
