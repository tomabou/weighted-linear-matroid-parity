import WordGaugeBrush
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


abbrev Ink := Nat×Expr

def paintList : List Ink→Nat→List Code
  | [],_=>[]
  | (r,e)::xs,p=>paint r e p++paintList xs (p+8)
theorem paints (xs : List Ink) (pc : Nat) : (paintList xs pc).length=8*xs.length := by
  induction xs generalizing pc <;> simp [paintList,paintSize, *];omega

def Cells (σ : State b f) (p : Nat) (xs : List Nat) :=
  ∀j<xs.length,read σ (p+j)=Flat.atAxis xs j

structure Kept (σ τ : State b f) (p n : Nat) : Prop where
  other : ∀j,Small b j→j≠30→j≠32→(j<p∨p+n≤j)→ read τ j=read σ j
  data : τ.data=σ.data
  out : τ.out=σ.out

inductive Sample (σ : State b f) (H : File b) : List Ink → List Nat → Nat → Prop where
  | nil : Sample σ H [] [] 0
  | cons {xs : List Ink} {v : List Nat} {r i j t g : Nat} {e : Expr}
     (lo:r<30) (base:read σ r=i) (ev:Eval H.main H.env e j t) (fit:Small b (i+j))
     (rest:Sample σ H xs v g) :
     Sample σ H ((r,e)::xs) ((i+j)::v) (1+((t+2)+(6+13*j))+(1+1)+g)

theorem Sample.after {xs : List Ink} {v : List Nat} {g : Nat} (s : Sample σ H xs v g)
    (lo:37≤p) (fit:Small b (p+1)) :
    Sample (draw σ p n) H xs v g := by
  induction s with
  | nil=>exact .nil
  | cons l a ev f _ ih=>exact .cons l ((drawKeep lo fit (fit.down (by omega)) (by omega)
    (by omega) (by omega)).trans a) ev f ih

theorem printed {xs : List Ink} {v : List Nat} (loc : Site prog b pc (paintList xs pc))
    (ink : Sample σ H xs v n) (neg:atReg H.env .scale (-1)) (clear:H.env .hit=word b 0)
    (lo:37≤p) (ptr:read σ 30=p) (fit:Small b (p+v.length)) (ne:xs≠[]) :
    ∃τ,Run C I prog (atPC σ H pc) (.step (atPC τ H (pc+8*xs.length))) n ∧
      read τ 30=p+v.length ∧ Cells τ p v ∧ Kept σ τ p v.length := by
  have fix:save H .hit 0=H:=by
    unfold save
    suffices bind H.env .hit 0=H.env by rw [this]
    funext r;unfold bind;split
    next e=>rw [e,clear]
    rfl
  induction xs generalizing n v pc p σ with
  | nil=>contradiction
  | cons hd xs ih=>
    cases ink with
    | @cons _ v r i j t g e src base ev cap rest=>
      have sp:Small b (p+1):=fit.down (by simp)
      have act:=stroke (C:=C) (I:=I)
        (show Site prog b pc (paint r e pc) from loc.left) lo sp neg ptr base ev cap
      rw [fix] at act
      have first:=drawNew (σ:=σ) lo sp cap
      have pointer:=drawPtr (σ:=σ) (n:=i+j) sp
      by_cases emp:xs=[]
      · subst xs
        cases rest
        refine ⟨_,act,pointer,?_,?_,rfl,rfl⟩
        · intro l hl;rw [List.length_singleton] at hl
          rw [show l=0 by omega]
          exact first
        intro l sl a b mem
        exact drawKeep lo sp sl a b (by simp at mem;omega)
      have right: Site prog b (pc+8) (paintList xs (pc+8)):=loc.right
      have limit:Small b (p+1+v.length):=fit.down (by rw [List.length_cons];omega)
      obtain ⟨τ,run,up,all,kp⟩:=ih (σ:=draw σ p (i+j)) right (rest.after lo sp) (by omega) pointer limit emp
      rw [List.length_cons,List.length_cons,show pc+8*(xs.length+1)=pc+8+8*xs.length by omega]
      refine ⟨τ,act.append run,by omega,?_,?_,kp.data,kp.out⟩
      · intro l hl
        cases l with
        | zero=>exact (kp.other p (sp.down (by omega)) (by omega) (by omega) (.inl (by omega))).trans first
        | succ l=>
          rw [List.length_cons] at hl
          rw [show p+l.succ=p+1+l by omega]
          exact all l (by omega)
      intro l sl a b mem
      exact (kp.other l sl a b (by omega)).trans (drawKeep lo sp sl a b (by omega))
  
#print axioms printed
end WordRAM.FieldCPU.DonorScan.Deck
