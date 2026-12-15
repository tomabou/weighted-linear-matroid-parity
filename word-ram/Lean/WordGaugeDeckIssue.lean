import WordGaugeDeck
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


namespace Issue
def cmds:List Ink→Nat→List Code
  | [],_=>[]
  | (r,e)::xs,p=>[.ordinary (.lit (.reg r) 0)]++(fetchAdd r e (p+1)++cmds xs (p+6))

theorem len (xs:List Ink) (n:Nat):(cmds xs n).length=6*xs.length:=by
  induction xs generalizing n <;>simp [cmds,fetchAdd,countCode, *];omega

def putIx (σ:State b f):List (Nat×Nat)→State b f
  | []=>σ
  | (r,v)::xs=>putIx (write σ r v) xs

theorem frame {xs:List (Nat×Nat)} (si:Small b i)
    (ok:∀p∈xs,Small b p.1 ∧ i≠p.1):
    read (putIx σ xs) i=read σ i:=by
  induction xs generalizing σ with
  | nil=>rfl
  | cons h xs ih=>
    rw [putIx,ih (fun p m=>ok _ (List.mem_cons_of_mem _ m))]
    exact write_other _ _ (ok _ List.mem_cons_self).1 si (ok _ List.mem_cons_self).2

inductive Provides (H:File b):List Ink→List (Nat×Nat)→Nat→Prop where
  | nil:Provides H [] [] 0
  | cons {xs:List Ink} {ys:List (Nat×Nat)} {r v t j:Nat} {e:Expr}
    (ev:Eval H.main H.env e v t) (sm:Small b v) (rest:Provides H xs ys j):
    Provides H ((r,e)::xs) ((r,v)::ys) (9+t+13*v+j)

theorem perform {xs:List Ink} {ys:List (Nat×Nat)} (num:xs≠[]) (loc:Site prog b pc (cmds xs pc))
    (m:Provides H xs ys j) (neg:atReg H.env .scale (-1)) (zero:H.env .hit=word b 0):
    Run C I prog (atPC σ H pc) (.step (atPC (putIx σ ys) H (pc+6*xs.length))) j:=by
  induction m generalizing pc σ with
  | nil=>contradiction
  | @cons xs ys r v t j e ev sm rest ih=>
    have first:=WordBootRows.litAt (C:=C) (I:=I) (σ:=σ) (H:=H) (r:=r) (z:=0)
      (loc.cap.down (by omega:pc≤_)) (loc.line 0 (by simp [len]))
    have l:=exportNat (C:=C) (I:=I) (σ:=write σ r 0)
      (show Site prog b (pc+1) (fetchAdd r e (pc+1)) from loc.right.left)
      neg (write_read σ r small_zero) ev (by simpa using sm)
    have eq:save H .hit 0=H:=by
      unfold save
      suffices bind H.env .hit 0=H.env by rw [this]
      funext r;unfold bind;split
      next d=>rw [d,zero]
      rfl
    rw [Nat.zero_add,twice,eq] at l
    have go:=Run.more first l
    rw [show 1+(t+2+(6+13*v))=9+t+13*v by omega] at go
    by_cases emp:xs=[]
    · subst xs;cases rest
      exact go
    rw [List.length_cons,show pc+6*(xs.length+1)=pc+6+6*xs.length by omega]
    exact go.append (ih emp (show Site prog b (pc+6) (cmds xs (pc+6)) from loc.right.right))

#print axioms perform
end Issue
end WordRAM.FieldCPU.DonorScan.Deck
