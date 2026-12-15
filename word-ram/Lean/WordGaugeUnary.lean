import WordBootScanInit
import WordGaugePrice

namespace WordRAM.FieldCPU.DonorScan.Deck
open Lean.Grind WordRAM Ordinary Native ParityCode
open Native.Low32
open WordBootAuxCPU (atPC inst leAt jumpAt)
open WordBootCursor (write write_read write_other bump bump_read bump_other addAt)
open WordBootGate (save captureAt)
open WordBootScanInit (movAt)
set_option maxHeartbeats 2000000
set_option maxRecDepth 9000
set_option linter.unusedSectionVars false

variable {F : Type} [Lean.Grind.Field F] [DecidableEq F] {b f m n i j k t pc r d a p l : Nat}
  {C : Codec F f} {I : InputROM b f} {prog : List Code}
  {σ τ : State b f} {H Y : File b} {e : Expr} {ρ : Env b} {h : Mem b}

abbrev read (σ : State b f) (i : Nat) := labelAt σ (.reg i)

structure Site (prog : List Code) (b p : Nat) (xs : List Code) : Prop where
  cap : Small b (p+xs.length)
  line : ∀i<xs.length,prog.getD (p+i) (.ordinary .abort)=xs.getD i (.ordinary .abort)

theorem Site.left {xs ys : List Code} (loc : Site prog b p (xs++ys)) : Site prog b p xs := by
  refine ⟨loc.cap.down (by simp),fun i hi=>?_⟩
  rw [loc.line i (by simp;omega),List.getD,List.getD,List.getElem?_append_left hi]
theorem Site.right {xs ys : List Code} (loc : Site prog b p (xs++ys)) :
    Site prog b (p+xs.length) ys := by
  refine ⟨loc.cap.down (by simp [Nat.add_assoc]),fun i hi=>?_⟩
  rw [Nat.add_assoc,loc.line _ (by simp [hi]),List.getD,List.getD,List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left]

theorem twice (σ : State b f) (a i j : Nat) : write (write σ a i) a j = write σ a j := by
  unfold write
  congr 1
  funext t
  simp only [ParityMachine.put]
  split <;>rfl

theorem save_eq (H : File b) (r : Reg) (v t : Int) : save (save H r v) r t = save H r t := by
  unfold save
  congr 1
  funext k;simp only [bind];split <;>rfl

theorem compute {dst : Reg} {v : Int} (room : Small b pc)
    (entry : prog.getD pc (.ordinary .abort) = .compute false dst e)
    (ev : Eval H.main H.env e v t) (fit : Fits b v) :
    Tick C I prog (atPC σ H pc) (.step (atPC σ (save H dst v) (pc+1))) (t+2) := by
  unfold Tick Native.fetch atPC
  change Do C I (go σ pc) H (prog.getD (idx b pc).val _) _ _
  rw [idx_eq room,entry]
  have eq : onward (go σ pc) { H with env := bind H.env dst v } =
      .step (atPC σ (save H dst v) (pc+1)) := by
    simp only [onward,next,go,save,atPC,idx_eq room]
  simp only [atPC] at eq
  rw [←eq];exact .compute ev fit

def countCode (r pc : Nat) : List Code :=
  [.branch (.reg .hit) .zero (pc+4),.ordinary (.inc (.reg r) (.reg r)),
   .compute false .hit (.add (.reg .hit) (.reg .scale)),.ordinary (.jump pc)]
def fetchAdd (r : Nat) (e : Expr) (pc : Nat) := [.compute false .hit e]++countCode r (pc+1)

theorem test (sz:Small b pc)
    (line : prog.getD pc (.ordinary .abort)=.branch (.reg .hit) .zero t)
    (val : atReg H.env .hit n) :
    Tick C I prog (atPC σ H pc) (.step (atPC σ H (if n=0 then t else pc+1))) 6 := by
  have act:Tick C I prog (atPC σ H pc) (chosen (go σ pc) H n 0 t) 6:=by
    unfold Tick Native.fetch atPC
    change Do C I (go σ pc) H (prog.getD (idx b pc).val _) _ _
    rw [idx_eq sz,line]
    exact .branch (var_read val) zero_read
  have eq:chosen (go σ pc) H n 0 t=.step (atPC σ H (if n=0 then t else pc+1)):=by
    unfold chosen atPC next go
    rw [idx_eq sz]
    by_cases z:n=0 <;> simp [z]
  rw [eq] at act;exact act

theorem addValue (loc : Site prog b pc (countCode r pc))
    (neg : atReg H.env .scale (-1))
    (val : read σ r=i) (fit : Small b (i+n)) :
    Run C I prog (atPC σ (save H .hit n) pc)
      (.step (atPC (write σ r (i+n)) (save H .hit 0) (pc+4))) (6+13*n) := by
  have sz:Small b (pc+4):=loc.cap
  have room (j:Nat) (h:j≤4):Small b (pc+j):=sz.down (by omega)
  induction n generalizing σ i with
  | zero=>
    have same:write σ r i=σ:=by
      rw [←val]
      have e:idx b (read σ r)=σ.ix (idx b r):=Fin.ext (idx_eq (σ.ix (idx b r)).isLt)
      unfold write
      rw [e]
      suffices ParityMachine.put σ.ix (idx b r) (σ.ix (idx b r))=σ.ix by rw [this]
      funext i;unfold ParityMachine.put;split <;>simp_all
    rw [Nat.add_zero,same,Int.natCast_zero]
    exact .one (test (room 0 (by decide)) (t:=pc+4) (n:=0) (loc.line 0 (by simp [countCode]))
      (one_bound small_zero))
  | succ n ih=>
    let G:=save H .hit (n+1:Nat)
    have x:atReg G.env .hit (n+1:Nat):=one_bound (fit.down (by omega))
    have y:atReg G.env .scale (-1):=neg
    have op:=test (C:=C) (I:=I) (σ:=σ) (room 0 (by decide)) (t:=pc+4) (loc.line 0 (by simp [countCode])) x
    rw [ite_eq_right (Nat.succ_ne_zero n)] at op
    have up:=addAt (C:=C) (I:=I) (σ:=σ) (H:=G) (r:=r) (room 1 (by decide)) (loc.line 1 (by simp [countCode]))
    have z:Small b n:=fit.down (by omega)
    have down : Eval G.main G.env (.add (.reg .hit) (.reg .scale)) n 3:=by
      have d:=Eval.add (h:=G.main) (var_read x) (var_read y) (by rw [show ((n+1:Nat):Int)+ -1=n by omega];exact nat_fits z)
      simpa using d
    have run:=compute (C:=C) (I:=I) (σ:=bump σ r) (dst:=.hit) (room 2 (by decide))
      (loc.line 2 (by simp [countCode])) down (nat_fits z)
    unfold G at run
    rw [save_eq] at run
    have go:=jumpAt (C:=C) (I:=I) (σ:=bump σ r) (H:=save H .hit n) (dest:=pc)
      (room 3 (by decide)) (loc.line 3 (by simp [countCode]))
    have cont:=ih (i:=i+1) (σ:=bump σ r)
      ((bump_read _ _ (by rw [show labelAt σ (.reg r)=i from val];exact fit.down (by omega))).trans
        (by rw [show labelAt σ (.reg r)=i from val])) (fit.down (by omega))
    unfold bump at cont
    rw [twice,show i+1+n=i+(n+1) by omega] at cont
    rw [show 6+13*(n+1)=6+(1+(5+(1+(6+13*n)))) by omega]
    exact .more op (.more up (.more run (.more go cont)))

theorem exportNat (loc : Site prog b pc (fetchAdd r e pc))
    (neg : atReg H.env .scale (-1)) (address : read σ r=i)
    (ev : Eval H.main H.env e n t) (fit : Small b (i+n)) :
    Run C I prog (atPC σ H pc) (.step (atPC (write σ r (i+n)) (save H .hit 0) (pc+5)))
      ((t+2)+(6+13*n)) := by
  have a:=compute (C:=C) (I:=I) (σ:=σ) (dst:=.hit)
    (loc.cap.down (show pc≤pc+(fetchAdd r e pc).length by omega))
    (loc.line 0 (by simp [fetchAdd])) ev (nat_fits (fit.down (by omega)))
  exact .more a (addValue loc.right neg address fit)

#print axioms exportNat
end WordRAM.FieldCPU.DonorScan.Deck
