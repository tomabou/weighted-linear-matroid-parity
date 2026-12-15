import WordGaugeStream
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


variable {old new : Nat→Nat} {u : Expr}

def Filled (σ : State b f) (a p j k : Nat) (old new : Nat→Nat) :=
  ∀i<k,Cells σ (p+4*i) (row a (old (j+i)) (new (j+i)))

def Stable (H Y : File b) := H.main=Y.main ∧ H.aux=Y.aux ∧
    ∀r:Reg,r≠.inner→ r≠.hit→H.env r=Y.env r

theorem fill (loc : Site prog b pc (loop e u pc)) (s : Source H e u a n t old new)
    (clear:H.env .hit=word b 0) (inp : Input σ a n p j) (k:Nat) (len:j+k=n)
    (low:37≤p) (fit:Small b (p+4*k)) :
    ∃τ Y q, Run C I prog (atPC σ H pc) (.step (atPC τ Y (pc+36))) q ∧
      Input τ a n (p+4*k) n ∧ Filled τ a p j k old new ∧ Pad σ τ p (4*k) ∧ Stable H Y ∧
      q≤1+(55+3*t)*k := by
  induction k generalizing σ H j p with
  | zero=>
    have sz:Small b (pc+36):=loc.cap
    have l:=leAt (C:=C) (I:=I) (σ:=σ) (H:=H) (a:=36) (c:=31) (dest:=pc+36)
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
    have m: p+4+4*k=p+4*(k+1):=by omega
    rw [m] at d
    refine ⟨τ,Y,_,ev.append run,d,?_,
      ⟨fun i si l e=>(kp.other i si l (by omega)).trans (fr.other i si l (by omega)),
        kp.data.trans fr.data,kp.out.trans fr.out⟩,
      ⟨pres.1,pres.2.1,?_⟩,by rw [Nat.mul_succ];omega⟩
    · intro i hi
      cases i with
      | zero=>
        intro l hl
        change l<4 at hl
        exact (kp.other _ (fit.down (by omega)) (by omega) (by omega)).trans (c l hl)
      | succ i=>
        rw [show j+i.succ=j+1+i by omega,show p+4*i.succ=p+4+4*i by omega]
        exact all i (by omega)
    intro r a b
    have keep:=pres.2.2 r a b
    simpa [save,bind,a] using keep

def loader (e u:Expr) (pc:Nat) : List Code :=
  [.ordinary (.lit (.reg 31) 0),.compute false .hit .zero]++loop e u (pc+2)
theorem loaderLength (e u:Expr) (pc:Nat) : (loader e u pc).length=38:=rfl

theorem transfer (loc : Site prog b pc (loader e u pc)) (src : Source (save H .hit 0) e u a n t old new)
    (base:read σ 27=a) (zero:read σ 29=0) (ptr:read σ 30=p) (count:read σ 36=n)
    (low:37≤p) (fit:Small b (p+4*n)) :
    ∃τ Y q, Run C I prog (atPC σ H pc) (.step (atPC τ Y (pc+38))) q ∧
      Input τ a n (p+4*n) n ∧ Filled τ a p 0 n old new ∧ Pad σ τ p (4*n) ∧ Stable H Y ∧
      q≤5+(55+3*t)*n := by
  have sz:Small b (pc+38):=loc.cap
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
end WordRAM.FieldCPU.DonorScan.Deck
