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


namespace Bits
structure Source (H : File b) (e:Expr) (n t:Nat) (flag:Nat→Nat) : Prop where
  neg : atReg H.env .scale (-1)
  val : ∀j<n,∃k,Eval H.main (bind H.env .inner j) e (flag j) k ∧ k+13*flag j≤t ∧ Small b (flag j)

def feed (e:Expr) : List Ink := [(29,e)]
def loop (e : Expr) (pc : Nat) : List Code :=
  [.ordinary (.le (.reg 36) (.reg 31) (pc+12)),.capture .inner (.reg 31)] ++
  (paintList (feed e) (pc+2) ++ [.ordinary (.inc (.reg 31) (.reg 31)),.ordinary (.jump pc)])
theorem length (e : Expr) (pc : Nat) : (loop e pc).length=12 := rfl
variable {flag:Nat→Nat}
theorem Source.shift (s : Source H e n t flag) (j:Nat) :
    Source (save H .inner j) e n t flag := by
  refine ⟨s.neg,?_⟩
  intro i mi
  change ∃k,Eval (save (save H .inner j) .inner i).main (save (save H .inner j) .inner i).env _ _ k ∧ _
  rw [save_eq];exact s.val _ mi

theorem Source.draw (s : Source H e n t flag) (inp : Input σ a n p j)
    (lt:j<n) :
    ∃q,Sample σ (save H .inner j) (feed e) [flag j] q ∧ q≤11+t := by
  obtain ⟨k,v,fee,sm⟩:=s.val j lt
  have ev:Eval (save H .inner j).main (save H .inner j).env e (flag j) k:=v
  have q:=Sample.cons (by decide : 29<30) inp.zero ev (by simpa using sm) .nil
  rw [Nat.zero_add] at q
  exact ⟨_,q,by omega⟩

theorem one (loc : Site prog b pc (loop e pc)) (s : Source H e n t flag)
    (clear:H.env .hit=word b 0) (inp : Input σ a n p j) (lt:j<n)
    (low:37≤p) (fit:Small b (p+1)) :
    ∃τ q, Run C I prog (atPC σ H pc) (.step (atPC τ (save H .inner j) pc)) q ∧
      Input τ a n (p+1) (j+1) ∧ Cells τ p [flag j] ∧ Pad σ τ p 1 ∧ q≤17+t := by
  have sz:Small b (pc+12):=loc.cap
  have sz' (i : Nat) (l:i≤12):Small b (pc+i):=sz.down (by omega)
  have l:=leAt (C:=C) (I:=I) (σ:=σ) (H:=H) (a:=36) (c:=31) (dest:=pc+12)
    (sz' 0 (by decide)) (loc.line 0 (by simp [length]))
  change Tick _ _ _ _ (.step (atPC σ H (if read σ 36≤read σ 31 then _ else _))) _ at l
  rw [inp.count,inp.counter,ite_eq_right (by omega)] at l
  have m:=captureAt (C:=C) (I:=I) (σ:=σ) (H:=H) (dst:=.inner) (a:=.reg 31)
    (sz' 1 (by decide)) (loc.line 1 (by simp [length]))
  rw [show labelAt σ (.reg 31)=j from inp.counter] at m
  obtain ⟨q,sample,fee⟩:=s.draw inp lt
  obtain ⟨g,ev,move,cells,same⟩:=printed (C:=C) (I:=I)
    (show Site prog b (pc+2) (paintList (feed e) (pc+2)) from loc.right.left)
    sample s.neg clear low inp.ptr fit (by simp [feed])
  have aft:=addAt (C:=C) (I:=I) (H:=save H .inner j) (σ:=g) (r:=31)
    (sz' 10 (by decide)) (loc.line 10 (by simp [length]))
  have rt:=jumpAt (C:=C) (I:=I) (H:=save H .inner j) (σ:=bump g 31) (dest:=pc)
    (sz' 11 (by decide)) (loc.line 11 (by simp [length]))
  have sm:Small b 31:=fit.down (by omega)
  have sk (i:Nat) (si:Small b i) (ne:i≠31) : read (bump g 31) i=read g i:=bump_other _ sm si ne
  have keep (i:Nat) (si:Small b i) (fr:i<30∨32<i) (off:i<p∨p+1≤i) :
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
  change i<1 at hi
  exact (sk _ (fit.down (by omega)) (by omega)).trans (cells i hi)

def Filled (σ : State b f) (p j k : Nat) (flag : Nat→Nat) :=
  ∀i<k,Cells σ (p+i) [flag (j+i)]

def Stable (H Y : File b) := H.main=Y.main ∧ H.aux=Y.aux ∧
    ∀r:Reg,r≠.inner→ r≠.hit→H.env r=Y.env r

theorem fill (loc : Site prog b pc (loop e pc)) (s : Source H e n t flag)
    (clear:H.env .hit=word b 0) (inp : Input σ a n p j) (k:Nat) (len:j+k=n)
    (low:37≤p) (fit:Small b (p+k)) :
    ∃τ Y q, Run C I prog (atPC σ H pc) (.step (atPC τ Y (pc+12))) q ∧
      Input τ a n (p+k) n ∧ Filled τ p j k flag ∧ Pad σ τ p (k) ∧ Stable H Y ∧
      q≤1+(17+t)*k := by
  induction k generalizing σ H j p with
  | zero=>
    have sz:Small b (pc+12):=loc.cap
    have l:=leAt (C:=C) (I:=I) (σ:=σ) (H:=H) (a:=36) (c:=31) (dest:=pc+12)
      (sz.down (show pc≤_ by omega)) (loc.line 0 (by simp [length]))
    change Tick _ _ _ _ (.step (atPC σ H (if read σ 36≤read σ 31 then _ else _))) _ at l
    rw [inp.count,inp.counter,ite_eq_left (by omega)] at l
    have cj:j=n:=by omega
    subst j
    exact ⟨_,_,_,.one l,inp,by intro _ _;omega,⟨fun _ _ _ _=>rfl,rfl,rfl⟩,
      ⟨rfl,rfl,fun _ _ _=>rfl⟩,by omega⟩
  | succ k ih=>
    obtain ⟨g,z,ev,in',c,fr,fee⟩:=one (C:=C) (I:=I) loc s clear inp (by omega) low (fit.down (by omega))
    obtain ⟨τ,Y,q,run,d,all,kp,pres,cost⟩:=ih (s.shift j) clear in' (by omega) (by omega) (fit.down (by omega))
    have m: p+1+k=p+(k+1):=by omega
    rw [m] at d
    refine ⟨τ,Y,_,ev.append run,d,?_,
      ⟨fun i si l e=>(kp.other i si l (by omega)).trans (fr.other i si l (by omega)),
        kp.data.trans fr.data,kp.out.trans fr.out⟩,
      ⟨pres.1,pres.2.1,?_⟩,by rw [Nat.mul_succ];omega⟩
    · intro i hi
      cases i with
      | zero=>
        intro l hl
        change l<1 at hl
        exact (kp.other _ (fit.down (by omega)) (by omega) (by omega)).trans (c l hl)
      | succ i=>
        rw [show j+i.succ=j+1+i by omega,show p+i.succ=p+1+i by omega]
        exact all i (by omega)
    intro r a b
    have keep:=pres.2.2 r a b
    simpa [save,bind,a] using keep

def loader (e:Expr) (pc:Nat) : List Code :=
  [.ordinary (.lit (.reg 31) 0),.compute false .hit .zero]++loop e (pc+2)
theorem loaderLength (e:Expr) (pc:Nat) : (loader e pc).length=14:=rfl

theorem transfer (loc : Site prog b pc (loader e pc)) (src : Source (save H .hit 0) e n t flag)
    (base:read σ 27=a) (zero:read σ 29=0) (ptr:read σ 30=p) (count:read σ 36=n)
    (low:37≤p) (fit:Small b (p+n)) :
    ∃τ Y q, Run C I prog (atPC σ H pc) (.step (atPC τ Y (pc+14))) q ∧
      Input τ a n (p+n) n ∧ Filled τ p 0 n flag ∧ Pad σ τ p (n) ∧ Stable H Y ∧
      q≤5+(17+t)*n := by
  have sz:Small b (pc+14):=loc.cap
  have start:=WordBootRows.litAt (C:=C) (I:=I) (σ:=σ) (H:=H) (r:=31) (z:=0)
    (sz.down (show pc≤_ by omega)) (loc.line 0 (by simp [loaderLength]))
  have clear:=compute (C:=C) (I:=I) (σ:=write σ 31 0) (H:=H) (dst:=.hit)
    (sz.down (show pc+1≤_ by omega)) (loc.line 1 (by simp [loaderLength])) Eval.zero fits_zero
  have si:Small b 31:=fit.down (by omega)
  have same (i:Nat) (le:i≤36) (ne:i≠31):read (write σ 31 0) i=read σ i:=
    write_other _ _ si (fit.down (by omega)) ne
  have inp:Input (write σ 31 0) a n p 0:=
    ⟨(same _ (by decide) (by decide)).trans base,(same _ (by decide) (by decide)).trans zero,
     (same _ (by decide) (by decide)).trans ptr,write_read _ _ small_zero,
     (same _ (by decide) (by decide)).trans count⟩
  obtain ⟨τ,Y,q,run,done,cells,fr,pres,fee⟩:=fill (C:=C) (I:=I) loc.right src rfl inp n
    (by omega) low fit
  refine ⟨_,_,1+(3+q),.more start (.more clear run),done,cells,⟨?_,fr.data,fr.out⟩,
    ⟨pres.1,pres.2.1,?_⟩,by omega⟩
  · intro i hi keep off
    exact (fr.other _ hi keep off).trans (write_other _ _ si hi (by omega))
  intro r a b;simpa [save,bind,b] using pres.2.2 r a b

#print axioms transfer
end Bits
end WordRAM.FieldCPU.DonorScan.Deck
