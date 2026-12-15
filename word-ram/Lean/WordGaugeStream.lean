import WordGaugePrint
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


structure Source (H : File b) (e d:Expr) (a n t:Nat) (old new:Nat→Nat) : Prop where
  neg : atReg H.env .scale (-1)
  oldAt : ∀j<n,∃k,Eval H.main (bind H.env .inner j) e (old j) k ∧ k+13*old j≤t ∧ Small b (a+old j)
  newAt : ∀j<n,∃k,Eval H.main (bind H.env .inner j) d (new j) k ∧ k+13*new j≤t ∧ Small b (new j)

def feed (e d : Expr) : List Ink := [(29,e),(27,e),(29,d),(29,.zero)]
def loop (e d : Expr) (pc : Nat) : List Code :=
  [.ordinary (.le (.reg 36) (.reg 31) (pc+36)),.capture .inner (.reg 31)] ++
  (paintList (feed e d) (pc+2) ++ [.ordinary (.inc (.reg 31) (.reg 31)),.ordinary (.jump pc)])
theorem length (e d : Expr) (pc : Nat) : (loop e d pc).length=36 := rfl
def row (a i j : Nat) := [i,a+i,j,0]

structure Input (σ : State b f) (a n p j : Nat) : Prop where
  base : read σ 27=a
  zero : read σ 29=0
  ptr : read σ 30=p
  counter : read σ 31=j
  count : read σ 36=n

structure Pad (σ τ : State b f) (p m : Nat) : Prop where
  other : ∀i,Small b i→(i<30∨32<i)→(i<p∨p+m≤i)→ read τ i=read σ i
  data : τ.data=σ.data
  out : τ.out=σ.out

variable {old new : Nat→Nat} {u : Expr}

theorem Source.shift (s : Source H e u a n t old new) (j:Nat) :
    Source (save H .inner j) e u a n t old new := by
  refine ⟨s.neg,?_,?_⟩
  · intro i mi
    change ∃k,Eval (save (save H .inner j) .inner i).main (save (save H .inner j) .inner i).env _ _ k ∧ _
    rw [save_eq];exact s.oldAt _ mi
  intro i mi
  change ∃k,Eval (save (save H .inner j) .inner i).main (save (save H .inner j) .inner i).env _ _ k ∧ _
  rw [save_eq];exact s.newAt _ mi

theorem Source.draw (s : Source H e u a n t old new) (inp : Input σ a n p j)
    (lt:j<n) :
    ∃q,Sample σ (save H .inner j) (feed e u) (row a (old j) (new j)) q ∧ q≤49+3*t := by
  obtain ⟨k,oldAt,ko,so⟩:=s.oldAt j lt
  obtain ⟨l,newAt,kn,sn⟩:=s.newAt j lt
  have ev:Eval (save H .inner j).main (save H .inner j).env e (old j) k:=oldAt
  have v:Eval (save H .inner j).main (save H .inner j).env u (new j) l:=newAt
  have q:=Sample.cons (by decide : 29<30) inp.zero ev (so.down (by omega))
    (.cons (by decide : 27<30) inp.base ev so
      (.cons (by decide : 29<30) inp.zero v (sn.down (by omega)) (.cons (by decide : 29<30)
        inp.zero (show Eval (save H .inner j).main (save H .inner j).env .zero (0:Nat) 1 from .zero)
          small_zero .nil)))
  simp only [Nat.zero_add] at q
  exact ⟨_,q,by omega⟩

theorem one (loc : Site prog b pc (loop e u pc)) (s : Source H e u a n t old new)
    (clear:H.env .hit=word b 0) (inp : Input σ a n p j) (lt:j<n)
    (low:37≤p) (fit:Small b (p+4)) :
    ∃τ q, Run C I prog (atPC σ H pc) (.step (atPC τ (save H .inner j) pc)) q ∧
      Input τ a n (p+4) (j+1) ∧ Cells τ p (row a (old j) (new j)) ∧ Pad σ τ p 4 ∧ q≤55+3*t := by
  have sz:Small b (pc+36):=loc.cap
  have sz' (i : Nat) (l:i≤36):Small b (pc+i):=sz.down (by omega)
  have l:=leAt (C:=C) (I:=I) (σ:=σ) (H:=H) (a:=36) (c:=31) (dest:=pc+36)
    (sz' 0 (by decide)) (loc.line 0 (by simp [length]))
  change Tick _ _ _ _ (.step (atPC σ H (if read σ 36≤read σ 31 then _ else _))) _ at l
  rw [inp.count,inp.counter,ite_eq_right (by omega)] at l
  have m:=captureAt (C:=C) (I:=I) (σ:=σ) (H:=H) (dst:=.inner) (a:=.reg 31)
    (sz' 1 (by decide)) (loc.line 1 (by simp [length]))
  rw [show labelAt σ (.reg 31)=j from inp.counter] at m
  obtain ⟨q,sample,fee⟩:=s.draw inp lt
  obtain ⟨g,ev,move,cells,same⟩:=printed (C:=C) (I:=I)
    (show Site prog b (pc+2) (paintList (feed e u) (pc+2)) from loc.right.left)
    sample s.neg clear low inp.ptr fit (by simp [feed])
  have aft:=addAt (C:=C) (I:=I) (H:=save H .inner j) (σ:=g) (r:=31)
    (sz' 34 (by decide)) (loc.line 34 (by simp [length]))
  have rt:=jumpAt (C:=C) (I:=I) (H:=save H .inner j) (σ:=bump g 31) (dest:=pc)
    (sz' 35 (by decide)) (loc.line 35 (by simp [length]))
  have sm:Small b 31:=fit.down (by omega)
  have sk (i:Nat) (si:Small b i) (ne:i≠31) : read (bump g 31) i=read g i:=bump_other _ sm si ne
  have keep (i:Nat) (si:Small b i) (fr:i<30∨32<i) (off:i<p∨p+4≤i) :
      read (bump g 31) i=read σ i :=
    (sk i si (by omega)).trans (same.other i si (by omega) (by omega) off)
  have cur:labelAt g (.reg 31)=j:=(same.other _ sm (by decide) (by decide) (.inl (by omega))).trans inp.counter
  have sn:Small b n:=by rw [←inp.count];exact (σ.ix (idx b 36)).isLt
  refine ⟨_,1+(3+(q+(1+1))),.more l (.more m (ev.append (.more aft (.one rt)))),
    ⟨(keep _ (fit.down (by omega)) (by decide) (.inl (by omega))).trans inp.base,
     (keep _ (fit.down (by omega)) (by decide) (.inl (by omega))).trans inp.zero,
     (sk _ (fit.down (by omega)) (by decide)).trans move,?_,
     (keep _ (fit.down (by omega)) (by decide) (.inl (by omega))).trans inp.count⟩,
      ?_,⟨keep,same.data,same.out⟩,by omega⟩
  · exact (bump_read _ _ (sn.down (by rw [cur];omega))).trans (by rw [cur])
  intro i hi
  change i<4 at hi
  exact (sk _ (fit.down (by omega)) (by omega)).trans (cells i hi)

#print axioms one
end WordRAM.FieldCPU.DonorScan.Deck
