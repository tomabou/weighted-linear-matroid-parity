import WordGaugeUnary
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


theorem toPtr (room : Small b pc)
    (entry : prog.getD pc (.ordinary .abort)=.ordinary (.mov (.ptr r) (.reg d)))
    (dst : read σ r=j) (val : read σ d=i) :
    Tick C I prog (atPC σ H pc) (.step (atPC (write σ j i) H (pc+1))) 1 := by
  apply inst room entry (R:=.step _)
  unfold dispatch si socket next go write
  simp only [idx_eq room]
  have out : idx b j = σ.ix (idx b r):= by
    rw [←dst]
    exact Fin.ext (idx_eq (σ.ix (idx b r)).isLt)
  have eq : (σ.ix (idx b d)).val=i:=val
  rw [out,eq]

def paint (r : Nat) (e : Expr) (pc : Nat) : List Code :=
  [.ordinary (.mov (.reg 32) (.reg r))] ++ (fetchAdd 32 e (pc+1) ++
    [.ordinary (.mov (.ptr 30) (.reg 32)),.ordinary (.inc (.reg 30) (.reg 30))])

def draw (σ : State b f) (p v : Nat) :=
  write (write (write σ 32 v) p v) 30 (p+1)

theorem paintSize (r : Nat) (e : Expr) (pc : Nat) : (paint r e pc).length=8 := rfl

theorem drawPtr (fit : Small b (p+1)) :
    read (draw σ p n) 30=p+1:=write_read _ _ fit
theorem drawNew (low:37≤p) (fit : Small b (p+1)) (sm : Small b n) :
    read (draw σ p n) p=n := by
  exact (write_other _ _ (fit.down (by omega : 30≤_)) (fit.down (by omega : p≤_)) (by omega)).trans
    (write_read _ _ sm)

theorem drawKeep (low:37≤p) (fit : Small b (p+1))
    (si:Small b i) (n₁:i≠30) (n₂:i≠32) (n₃:i≠p) :
    read (draw σ p n) i=read σ i :=
  (write_other _ _ (fit.down (by omega)) si n₁).trans ((write_other _ _ (fit.down (by omega)) si n₃).trans
    (write_other _ _ (fit.down (by omega)) si n₂))

theorem stroke (loc : Site prog b pc (paint r e pc)) (low:37≤p) (fit:Small b (p+1))
    (neg : atReg H.env .scale (-1)) (cursor : read σ 30=p) (base : read σ r=i)
    (ev : Eval H.main H.env e n t) (cap : Small b (i+n)) :
    Run C I prog (atPC σ H pc)
      (.step (atPC (draw σ p (i+n)) (save H .hit 0) (pc+8))) (1+((t+2)+(6+13*n))+(1+1)) := by
  have sz:Small b (pc+8):=loc.cap
  have l:=movAt (C:=C) (I:=I) (σ:=σ) (H:=H) (r:=32) (sz.down (by omega : pc≤_))
    (loc.line 0 (by simp [paintSize])) base
  have m:=exportNat (C:=C) (I:=I) (σ:=write σ 32 i)
    (show Site prog b (pc+1) (fetchAdd 32 e (pc+1)) from loc.right.left)
    neg (write_read _ _ (cap.down (Nat.le_add_right i n))) ev cap
  rw [twice] at m
  let y:=write σ 32 (i+n)
  have read30 : read y 30=p:=(write_other _ _ (fit.down (by omega : 32≤_)) (fit.down (by omega : 30≤_))
    (by decide)).trans cursor
  have store:=toPtr (C:=C) (I:=I) (σ:=y) (H:=save H .hit 0) (r:=30) (d:=32)
    (sz.down (by omega : pc+6≤_)) (loc.line 6 (by simp [paintSize])) read30 (write_read σ 32 cap)
  have step:=addAt (C:=C) (I:=I) (σ:=write y p (i+n)) (H:=save H .hit 0) (r:=30)
    (sz.down (by omega : pc+7≤_)) (loc.line 7 (by simp [paintSize]))
  unfold bump at step
  rw [write_other _ _ (fit.down (by omega : p≤_)) (fit.down (by omega : 30≤_)) (by omega),
    show labelAt y (.reg 30)=p from read30] at step
  exact (Run.more l m).append (.more store (.one step))

#print axioms stroke
end WordRAM.FieldCPU.DonorScan.Deck
