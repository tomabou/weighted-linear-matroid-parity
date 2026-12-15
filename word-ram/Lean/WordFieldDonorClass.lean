import WordFieldDonorImage
import WordGaugeRelocated
import WordGaugeClassLast
import WordBootGate

/-! Constant-time full price comparison after exact radix classification
of both the auxiliary vector and the shifted primary word. The ordinary
IDs identify source slots, not the classes themselves. -/
namespace WordRAM.FieldCPU.DonorClass
open Lean.Grind WordRAM Ordinary Native ParityCode ParityPrice
open WordBootAuxCPU (atPC jumpAt)
open WordBootGate (save captureAt captured ownEnv)


set_option maxRecDepth 8200
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false

def rankAt (r : Reg) : Expr := .load .gram (.reg .seen) (.reg r) .zero
def diff : Expr := .add (rankAt .outer) (.mul (.reg .scale) (rankAt .inner))

theorem diffEval {b m i j : Nat} {h : Mem b} {ρ : Env b} {r : Nat→Nat}
    (rank : WordRAM.GaugeRelocated.Ranks h m r) (plane : atReg ρ .seen 22) (a : atReg ρ .outer i)
    (c : atReg ρ .inner j) (neg : atReg ρ .scale (-1)) (hi : i<m) (hj : j<m) :
    Eval h ρ diff ((r i:Int)-r j) 11 := by
  have fi := rank.small i hi
  have fj := rank.small j hj
  have q : Eval h ρ (rankAt .outer) (r i) 4 := by
    rw [←rank.read i hi];exact .load (var_read plane) (var_read a) zero_read
  have t : Eval h ρ (rankAt .inner) (r j) 4 := by
    rw [←rank.read j hj];exact .load (var_read plane) (var_read c) zero_read
  have mul : Fits b ((-1:Int)*(r j:Int)) := by simp [Fits];exact fj
  have add : Fits b ((r i:Int)+(-1)*(r j:Int)) := by
    unfold Fits
    unfold Small at fi fj
    omega
  rw [show (r i:Int)-r j=(r i:Int)+(-1)*(r j:Int) by omega]
  exact .add q (.mul (var_read neg) t mul) add

def priceCode (yes no : Nat) : List Code :=
  [.capture .outer (.reg 32),.capture .inner (.reg 25),
   Equality.branch diff .zero yes,.ordinary (.jump no)]

structure Placed (prog : List Code) (p yes no : Nat) : Prop where
  donor : prog.getD p (.ordinary .abort)=.capture .outer (.reg 32)
  tip : prog.getD (p+1) (.ordinary .abort)=.capture .inner (.reg 25)
  compare : prog.getD (p+2) (.ordinary .abort)=Equality.branch diff .zero yes
  miss : prog.getD (p+3) (.ordinary .abort)=.ordinary (.jump no)

def receive (σ : State b f) (H : File b) :=
  save (save H .outer (labelAt σ (.reg 32))) .inner (labelAt σ (.reg 25))

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {b f p yes no m i j : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {H : File b}
  {prog : List Code} {r : Nat→Nat} {X : Lex P}

theorem compare (L : Placed prog p yes no) (fit : Small b (p+3)) (one : Small b 1)
    (neg : atReg H.env .scale (-1)) (bank : atReg H.env .seen 22) (rank : WordRAM.GaugeRelocated.Ranks H.main m r)
    (donor : labelAt σ (.reg 32)=i) (tip : labelAt σ (.reg 25)=j)
    (hi : i<m) (hj : j<m) (same : r i=r j ↔ X=0) :
    ∃ k,Run C I prog (atPC σ H p)
      (.step (atPC σ (receive σ H) (if X=0 then yes else no))) k ∧ k≤31 := by
  let A := save H .outer (labelAt σ (.reg 32))
  let B := receive σ H
  have room (d : Nat) (h:d≤3) : Small b (p+d) := fit.down (by omega)
  have pa := captureAt (C:=C) (I:=I) (σ:=σ) (H:=H)
    (show Small b p from fit.down (by omega)) L.donor
  have pb := captureAt (C:=C) (I:=I) (σ:=σ) (H:=A) (room 1 (by decide)) L.tip
  change Tick C I prog (atPC σ H p) (.step (atPC σ A (p+1))) 3 at pa
  change Tick C I prog (atPC σ A (p+1)) (.step (atPC σ B (p+2))) 3 at pb
  have a' : atReg A.env .outer i := by rw [←donor]; exact ownEnv H .outer (captured σ (.reg 32))
  have a : atReg B.env .outer i := one_saved (i:=.outer) (j:=.inner) (k:=labelAt σ (.reg 25)) a' (by decide)
  have c : atReg B.env .inner j := by rw [←tip]; exact ownEnv A .inner (captured σ (.reg 25))
  have neg' : atReg B.env .scale (-1) := by
    simpa [B,receive,save,bind,atReg] using neg
  have bank' : atReg B.env .seen 22 := by
    simpa [B,receive,save,bind,atReg] using bank
  have eva := diffEval rank bank' a c neg' hi hj
  have e : (r i:Int)-r j=0 ∧ (0:Int)=0 ↔ X=0 := by
    rw [←same]
    omega
  have op : fetch prog (go σ (p+2))=Equality.branch diff .zero yes := by
    simpa only [fetch,go,idx_eq (room 2 (by decide))] using L.compare
  have zero : Eval B.aux B.env .zero 0 1 := .zero
  obtain ⟨k,run,fee⟩ := Equality.step (C:=C) (I:=I) op neg' one eva zero e
  by_cases h:X=0
  · rw [ite_eq_left h] at run ⊢
    exact ⟨3+(3+k),.more pa (.more pb run),by omega⟩
  · rw [ite_eq_right h] at run ⊢
    have pc3 : next (go σ (p+2))=go σ (p+3) := by
      simp only [next,go,idx_eq (room 2 (by decide)),Nat.add_assoc,show (2:Nat)+1=3 by decide]
    rw [pc3] at run
    have jmp := jumpAt (C:=C) (I:=I) (σ:=σ) (H:=B) fit L.miss
    exact ⟨3+(3+(k+1)),.more pa (.more pb (run.append (.one jmp))),by omega⟩

#print axioms compare
end WordRAM.FieldCPU.DonorClass
