import WordRollBatch
import WordRollOwners
namespace WordRoll.Buckets
open Lean.Grind ParityCode ParityPrice ParityBud ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Packed (previous old back onReal maskBack renew)
open WordRelative.Source Reopen Reopen.Gauge WordOrbit.Address
open WordRAM.Native.Low32.Salary.Carry (turns)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {H : Harvest F P} {routes : Nat→List Nat}
  {i j k d n : Nat} {w : Books P} {e : Step}
  {T : TensorBlocks.Table} {c : Cursor sc u}

open WordRelative (Tagged joined)
open WordRAM.Native (Enabled)
open WordRAM.Native.Low32.Salary.Carry (index face inside renewal shiftedP)
open WordOrbit.Packed (priorAxis)
open WordSize (mainAxis maxPrice)
variable {ls : List Nat} {f g : Nat→Int} {X Y : ParityPrice.Lex P} {L : Nat→Nat→Int} {W : Nat}

open WordGram WordRAM
open WordRAM.Native.Stitch (putAt)
open WordRAM.Native.Linear (Rule)
open WordRAM.Native.Consult.Roster (Slot)
open WordRAM.Native.Repack.Active (sources)
variable {V : Store} {M : Nat→Int} {m a b K : Nat} {dec : Coord→Option Nat}
  {A B : List Nat} {D : Nat→Nat} {v : Coord→Int} {z : Int}


open WordRAM.Native.Low32.Salary.Carry (ptr remaining Controls marker turnSign polarity mem mask)
open WordRAM.Native.Dynamic (Feed Same)
open WordRAM.Native.Low32 (Const)
open WordWide (lit)
variable {J E : Native.File b} {h g : Mem b}


open WordRAM.Native.Low32.Ingest (inc)
open WordRAM.Native.Low32.Salary.Carry (remaining Controls marker polarity mem)
variable {S : WordTree.Masks} {ρ : Env b} {axis cnt : Expr} {p q : Nat}

def detect (axis : Expr) := Expr.test (.load .gram (lit 4) (.reg .ti) axis) (.reg .tj) (inc .ti)
def seek (axis count : Expr) := Expr.fold .ti .tj count (detect axis)

theorem probe (cfg : Const ρ) (len : Eval h ρ cnt n p) (room : Small b n)
    (v : ∀k z,Eval h (bind2 ρ .ti .tj k z) axis (i+1:Nat) q)
    (grid : ∀k<n,WordRAM.get h .gram 4 k (i+1)=if S k i then 1 else 0) :
    ∃t,Eval h ρ (seek axis cnt) (owner S i n) t ∧ t ≤ p+3+n*(q+18) := by
  have loop : ∀k≤n, ∃t, Iter h ρ .ti .tj (detect axis) k (owner S i k) t ∧ t≤1+k*(q+18) := by
    intro k;induction k with
    | zero=>intro _;exact ⟨_,.start,by omega⟩
    | succ k ih=>
      intro step
      have lt : k<n := step
      obtain ⟨t,r,fee⟩:=ih (Nat.le_of_lt lt)
      let η:=bind2 ρ .ti .tj k (owner S i k)
      have f : Const η := ⟨cfg.one,cfg.neg,cfg.space⟩
      have sk : Small b k:=room.down (by omega)
      have so:=room.down (Nat.le_trans (limit S i k) (Nat.le_of_lt lt))
      have key : atReg η .ti k := WordRAM.decode (nat_fits sk)
      have last : atReg η .tj (owner S i k) := WordRAM.decode (nat_fits so)
      have check : Eval h η (.load .gram (lit 4) (.reg .ti) axis)
          (if S k i then 1 else 0) (9+1+q+1) := by
        rw [←grid k lt]
        exact .load (f.literal _ (by decide)) (var_read key) (v _ _)
      rw [owner,Nat.succ_mul]
      split
      next yes =>
        rw [ite_eq_left yes] at check
        exact ⟨_,.step r sk (nat_fits so) (.no check (by decide)
          (Native.Low32.Ingest.Const.incAt f _ key (room.down step))),by omega⟩
      next no =>
        rw [ite_eq_right no] at check
        exact ⟨_,.step r sk (nat_fits so) (.yes check (var_read last)),by omega⟩
  obtain ⟨t,r,fee⟩:=loop n (Nat.le_refl _)
  exact ⟨_,.fold len r,by omega⟩

def tag := Expr.add (.mul (lit 2) (.reg .old)) (.reg .labels)
def charged := Expr.add (.load .gram (lit 6) tag (.reg .labels)) (.reg .labels)
def source := Expr.test charged (seek tag (.reg .outer)) .zero
def voter (H : Harvest F P) (u : Input F P) (l : Nat) :=
  if turns H (2*l) then owner (accounts H u).sets (2*l) (reserve H.board).cs.length else 0

theorem tagAt (cfg : Const ρ) (ix : atReg ρ .old i) (room : Small b (2*i+1)) :
    Eval h ρ tag (2*i+1:Nat) 9 := by
  have mul:=Eval.mul (h:=h) (cfg.literal 2 (by decide)) (var_read ix)
    (room.down (show (2*(i:Int)).natAbs ≤ 2*i+1 by omega))
  have t:=Eval.add mul (var_read cfg.one) (room.down (by omega))
  rw [show 2*(i:Int)+1=(2*i+1:Nat) by omega] at t
  exact t

theorem real (cfg : Const ρ) (ix : atReg ρ .old i) (room : Small b (2*i+1))
    (endAt : atReg ρ .outer (reserve H.board).cs.length)
    (turn : WordRAM.get h .gram 6 (2*i+1) 1=polarity H (2*i))
    (grid : ∀k<(reserve H.board).cs.length,WordRAM.get h .gram 4 k (2*i+1)=
      if (accounts H u).sets k (2*i) then 1 else 0) :
    ∃t,Eval h ρ source (voter H u i) t ∧ t ≤ 31+(reserve H.board).cs.length*27 := by
  have dir : Eval h ρ (.load .gram (lit 6) tag (.reg .labels)) (polarity H (2*i)) 24 := by
    rw [←turn];exact .load (cfg.literal _ (by decide)) (tagAt cfg ix room) (var_read cfg.one)
  have charge:=Eval.add dir (var_read cfg.one) (cfg.fits (by unfold polarity;split <;> decide))
  unfold voter
  split
  next yes =>
    rw [polarity,ite_eq_left yes,show (-1:Int)+1=0 by decide] at charge
    obtain ⟨t,e,f⟩:=probe (axis:=tag) (q:=9) cfg (var_read endAt) endAt.small
      (fun _ _ => tagAt ⟨cfg.one,cfg.neg,cfg.space⟩ ix room) grid
    exact ⟨_,.yes charge e,by omega⟩
  next no =>
    rw [polarity,ite_eq_right no] at charge
    exact ⟨_,.no charge (by decide) .zero,by omega⟩

def prev := Expr.add (.reg .old) (.reg .scale)
def representative := Expr.load .gram (lit 2) prev (lit 2)
def parent := seek representative prev

theorem prior (cfg : Const ρ) (ix : atReg ρ .old (k+1:Nat)) :
    Eval h ρ prev k 3 := by
  have z:=Eval.add (h:=h) (var_read ix) (var_read cfg.neg) (ix.small.down (by omega))
  rw [show ((k+1:Nat):Int)+ -1=k by omega] at z
  exact z

theorem child (cfg : Const ρ) (ix : atReg ρ .old (k+1:Nat))
    (key : WordRAM.get h .gram 2 k 2=(i+1:Nat))
    (grid : ∀j<k,WordRAM.get h .gram 4 j (i+1)=if S j i then 1 else 0) :
    ∃t,Eval h ρ parent (owner S i k) t ∧ t ≤ 6+k*32 := by
  apply probe (axis:=representative) (q:=14) cfg (prior cfg ix) (ix.small.down (by omega)) _ grid
  intro j z
  have c0 : Const (bind2 ρ .ti .tj j z):=⟨cfg.one,cfg.neg,cfg.space⟩
  rw [←key];exact .load (c0.literal 2 (by decide)) (prior c0 ix) (c0.literal 2 (by decide))

#print axioms child
#print axioms real
end WordRoll.Buckets
