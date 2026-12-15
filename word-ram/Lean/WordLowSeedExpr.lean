import WordLowSeedAxis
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

variable {P F : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {X Y : Lex P}
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}

namespace Seed
open PortController (span totalColumns)
open SinglePortStart PortEvent PortPivot
open PortChart (Job)
open ParityPriceDigits (count)
variable {J : Job F P} {T : TensorBlocks.Table} {y : Ctrl F P}


variable {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {file : File b} {code : List Code}
open Write

open PortController (slot loc Written)
open WordBootAuxCPU (atPC)
open WordBootGate (sample save)
open WordBootRow (Position)
variable {loop done p q z : Nat}

namespace Gate


open WordBootRow (Addr sample_eq move_position)
open WordBootCursor (bumpAll)
open WordBootRows (footer addrs)

namespace Serial

variable {launch odd : Bool} {x y₁ e : Expr} {w : Int}

def Reads (J : Job F P) (ρ : Env b) (x : Expr) (v : Int) (n : Nat) :=
  ∀ h, current J h J.u.m 0 → ∃ q, Eval h ρ x v q ∧ q≤n

theorem Reads.relax (a : Reads J ρ x v n) (size : n≤m) : Reads J ρ x v m := by
  intro h g
  obtain ⟨_,r,u⟩ := a h g
  exact ⟨_,r,Nat.le_trans u size⟩

theorem Reads.var {r : Reg} (a : atReg ρ r v) : Reads J ρ (.reg r) v 1 :=
  fun _ _=>⟨_,var_read a,Nat.le_refl _⟩

theorem Reads.lit (a : Const ρ) (v : Int) (size : -33≤v ∧ v≤33) :
    Reads J ρ (WordWide.lit v) v (1+2*v.natAbs) :=
  fun _ _=>⟨_,a.literal v size,Nat.le_refl _⟩

theorem Reads.add (a : Reads J ρ x v n) (d : Reads J ρ y₁ w m) (ok : Fits b (v+w)) :
    Reads J ρ (.add x y₁) (v+w) (n+m+1) := by
  intro h g
  obtain ⟨_,r,u⟩ := a h g
  obtain ⟨_,t,z⟩ := d h g
  exact ⟨_,.add r t ok,by omega⟩

theorem Reads.mul (a : Reads J ρ x v n) (d : Reads J ρ y₁ w m) (ok : Fits b (v*w)) :
    Reads J ρ (.mul x y₁) (v*w) (n+m+1) := by
  intro h g
  obtain ⟨_,r,u⟩ := a h g
  obtain ⟨_,t,z⟩ := d h g
  exact ⟨_,.mul r t ok,by omega⟩

def iffReg (r : Reg) (x y : Expr) : Expr :=
  .test (.add (.reg .old) (.mul (.reg .scale) (.reg r))) x y

theorem Reads.choose {r : Reg} (a : Start J ρ) (ix : atReg ρ .old i) (key : atReg ρ r k)
    (hit : Reads J ρ x v n) (miss : Reads J ρ y₁ w m) :
    Reads J ρ (iffReg r x y₁) (if i=k then v else w) (6+n+m) := by
  intro h g
  have is := ix.small
  have ks := key.small
  unfold Small at is ks
  have t := Eval.add (var_read (h:=h) ix)
    (.mul (var_read a.neg) (var_read key) (by unfold Fits;omega)) (by unfold Fits;omega)
  split
  · rw [show (i:Int)+ -1*k=0 by omega] at t
    obtain ⟨_,ev,c⟩ := hit h g
    exact ⟨_,.yes t ev,by omega⟩
  obtain ⟨_,ev,c⟩ := miss h g
  exact ⟨_,.no t (by omega) ev,by omega⟩

def centerExpr (launch : Bool) : Expr :=
  if launch then .add (.reg .width) (.reg .old) else .reg .old
def addrExpr (launch odd : Bool) : Expr :=
  .add (.add (.mul (lit 2) (centerExpr launch)) (if odd then .reg .labels else .zero)) (.reg .labels)
def directExpr (launch odd : Bool) : Expr :=
  if launch then if odd then .reg .labels else
    iffReg .hit (.reg .labels) (iffReg .blk (.reg .labels) (.reg .scale))
  else iffReg .seen (.reg .scale) (.reg .labels)
def saved := Expr.load .gram (lit 7) (.reg .old) (.reg .labels)
def turnExpr (launch odd : Bool) : Expr :=
  if launch then if odd then .reg .scale else .reg .labels
  else if odd then .mul (.reg .scale) saved else saved
def backupExpr (launch : Bool) : Expr :=
  if launch then .reg .width else .add (.reg .width) (.load .gram (lit 7) (.reg .old) .zero)

structure Here (J : Job F P) (ρ : Env b) (launch : Bool) (j : Nat) : Prop extends Start J ρ where
  ix : atReg ρ .old j
  lt : j<liveCount J launch

theorem Here.center (a : Here J ρ launch j) :
    Reads J ρ (centerExpr launch) (Serial.center J launch j) 3 := by
  have s := a.width.small.down (Nat.le_succ_of_le (Nat.le_of_lt (ltCenter a.lt)))
  cases launch
  · exact (Reads.var a.ix).relax (by decide)
  change Reads J ρ _ ((lim J.u+j:Nat):Int) _
  rw [Int.natCast_add]
  exact (Reads.var a.cols).add (.var a.ix) (by simpa only [Serial.center,ite_true,Int.natCast_add] using nat_fits s)

theorem Here.addr (a : Here J ρ launch j) (odd : Bool) :
    Reads J ρ (addrExpr launch odd) (axis J launch odd j+1:Nat) 13 := by
  have v := axisLt (odd:=odd) a.lt
  have sc := a.count.small
  unfold Small at sc
  have b₁ := (Reads.lit (J:=J) a.toConst 2 (by decide)).mul a.center (by
    unfold Fits;unfold axis at v;omega)
  have a₁ : Reads J ρ (if odd then .reg .labels else .zero) ((if odd then 1 else 0 : Nat):Int) 1 := by
    cases odd
    · exact fun _ _=>⟨_,.zero,Nat.le_refl _⟩
    exact Reads.var a.one
  unfold axis at v
  have b₂ := b₁.add a₁ (by unfold Fits;omega)
  unfold axis;rw [Int.natCast_add,Int.natCast_add,Int.natCast_mul]
  exact b₂.add (.var a.one) (by unfold Fits;omega)

theorem Here.direct (a : Here J ρ launch j) (odd : Bool) :
    Reads J ρ (directExpr launch odd) (polarity J launch odd j) 15 := by
  cases launch
  · exact (Reads.choose a.toStart a.ix a.line (.var a.neg) (.var a.one)).relax (by decide)
  cases odd
  · exact Reads.choose a.toStart a.ix a.top (.var a.one)
      (Reads.choose a.toStart a.ix a.mate (.var a.one) (.var a.neg))
  exact (Reads.var a.one).relax (by decide)

theorem Here.turn (a : Here J ρ launch j) (odd : Bool) :
    Reads J ρ (turnExpr launch odd) (direction J launch odd j) 20 := by
  have t := narrow (odd:=odd) a.lt
  cases launch
  · have val : Reads J ρ saved (heading J j) 18 := by
      intro h c
      have e : get h .gram 7 j 1=heading J j := (c _ a.lt).2
      rw [←e]
      exact ⟨18,.load (a.toConst.literal 7 (by decide)) (var_read a.ix) (var_read a.one),by decide⟩
    cases odd
    · exact val.relax (by decide)
    simp only [direction,Bool.false_eq_true,ite_true,ite_false] at t ⊢
    rw [←Int.neg_one_mul]
    exact (Reads.var a.neg).mul val (a.toConst.fits (by omega))
  cases odd
  · exact (Reads.var a.one).relax (by decide)
  exact (Reads.var a.neg).relax (by decide)

theorem Here.backup (a : Here J ρ launch j) :
    Reads J ρ (backupExpr launch) (Serial.backup J launch j) 20 := by
  have sm := a.width.small.down (Nat.le_succ_of_le (Nat.le_of_lt (edge_bound J (axis J launch true j))))
  rw [gate_eq] at sm
  cases launch
  · have val : Reads J ρ (.load .gram (lit 7) (.reg .old) .zero) (PortPivot.gate J.u j) 18 := by
      intro h c
      have e : get h .gram 7 j 0=PortPivot.gate J.u j := (c _ a.lt).1
      rw [←e]
      exact ⟨18,.load (a.toConst.literal 7 (by decide)) (var_read a.ix) zero_read,by decide⟩
    unfold Serial.backup at sm ⊢
    rw [Int.natCast_add]
    exact (Reads.var a.cols).add val (by simpa only [Int.natCast_add,Bool.false_eq_true,ite_false] using nat_fits sm)
  exact (Reads.var a.cols).relax (by decide)

def deltaExpr (launch odd : Bool) : Expr := .mul (directExpr launch odd) (turnExpr launch odd)
def baseExpr (launch odd : Bool) : Expr :=
  if launch then .mul (directExpr launch odd) (lit 2)
  else .mul (directExpr launch odd) (.add (lit 2) (.mul (lit (-2)) (turnExpr launch odd)))
def edgeExpr (launch odd : Bool) : Expr :=
  if launch then .zero else .mul (directExpr launch odd) (.mul (lit 2) (turnExpr launch odd))

theorem Here.delta (a : Here J ρ launch j) (odd : Bool) :
    Reads J ρ (deltaExpr launch odd) (Seed.delta J (axis J launch odd j)) 36 := by
  have t := small J (axis J launch odd j)
  unfold Seed.delta at *
  rw [polarity_eq a.lt,direction_eq a.lt] at t ⊢
  exact (a.direct odd).mul (a.turn odd) (a.toConst.fits (by omega))

theorem Here.edge (a : Here J ρ launch j) (odd : Bool) :
    Reads J ρ (edgeExpr launch odd) (Seed.edge J (axis J launch odd j)) 42 := by
  have t := small J (axis J launch odd j)
  have b₁ := narrow (odd:=odd) a.lt
  unfold Seed.edge at *
  rw [polarity_eq a.lt,direction_eq a.lt] at t ⊢
  simp only [isRaw a.lt] at t ⊢
  cases launch
  · simp only [ite_true] at t ⊢
    exact (a.direct odd).mul ((Reads.lit a.toConst 2 (by decide)).mul (a.turn odd)
      (a.toConst.fits (by omega))) (a.toConst.fits (by omega))
  simp only [Bool.true_eq_false,ite_false,Int.mul_zero]
  exact fun _ _=>⟨_,.zero,by decide⟩

theorem Here.base (a : Here J ρ launch j) (odd : Bool) :
    Reads J ρ (baseExpr launch odd) (Seed.base J (axis J launch odd j)) 48 := by
  have t := small J (axis J launch odd j)
  have b₁ := narrow (odd:=odd) a.lt
  unfold Seed.base at *
  rw [polarity_eq a.lt,direction_eq a.lt] at t ⊢
  simp only [isRaw a.lt] at t ⊢
  cases launch
  · simp only [ite_true,Int.sub_eq_add_neg,←Int.neg_mul] at t ⊢
    have w := (Reads.lit a.toConst (-2) (by decide)).mul (a.turn odd) (a.toConst.fits (by omega))
    have y := (Reads.lit a.toConst 2 (by decide)).add w (a.toConst.fits (by omega))
    exact (a.direct odd).mul y (a.toConst.fits (by omega))
  simp only [Bool.true_eq_false,ite_false] at t ⊢
  exact ((a.direct odd).mul (Reads.lit a.toConst 2 (by decide)) (a.toConst.fits (by omega))).relax (by decide)

#print axioms Here.base
#print axioms Here.edge
#print axioms Here.delta
end Serial
end Gate
end Seed
end WordRAM.Native.Low32
