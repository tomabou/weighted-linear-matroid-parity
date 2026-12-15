import WordGaugeDecoder
import WordGaugeClassArmed
import WordBasisLaunch
import WordAllocator



/-! Export row-versus-column orientation in the signed auxiliary bank. -/
namespace WordRAM.Native.Low32.Chrono.Spray.Sign
open Lean.Grind Ordinary Probe ParityCode
open WordBootAuxCPU (atPC jumpAt)
open WordBootGate (save ownEnv)
open WordWide (lit)
open WordRAM.GaugeRelocated (computeAt)
set_option maxRecDepth 8000
set_option maxHeartbeats 2800000
set_option linter.unusedSectionVars false
variable {F : Type} [Lean.Grind.Field F] [DecidableEq F]
  {b f i j N pc n l a q : Nat} {C:Codec F f} {I:InputROM b f}
  {σ:State b f} {H Y Z:File b} {h m t:Mem b} {prog:List Code} {ρ:Env b}
  {xs:List Nat} {name:Nat→Nat}


def sign (h:Mem b) (i:Nat):Int:=if get h .gram 8 14 (2*i)=0 then -4 else 4
def take:Expr:=.test (.load .gram (lit 8) (lit 14) (.add (.reg .outer) (.reg .outer))) (lit (-4)) (lit 4)
def write:Cmd:=.store .coeff (.reg .outer) (.reg .labels) .zero (.reg .ti)
def code (pc:Nat):List Code:=
  [.compute false .outer (.reg .terms),
   .branch (.reg .outer) .zero (pc+6),
   .compute false .outer (.add (.reg .outer) (.reg .scale)),
   .compute false .ti take,.execute true write,.ordinary (.jump (pc+1))]

theorem signAt (r:Const ρ) (pos:atReg ρ .outer i) (si:Small b (2*i)):
   Eval h ρ take (sign h i) 60:=by
  have d:=Eval.add (h:=h) (var_read pos) (var_read pos)
    (by rw [show (i:Int)+(i:Int)=(↑(2*i:Nat):Int) by omega];exact nat_fits si)
  rw [show (i:Int)+(i:Int)=(↑(2*i:Nat):Int) by omega] at d
  have e:=Eval.load (a:=.gram) (r.literal (8:Nat) (by decide)) (r.literal (14:Nat) (by decide)) d
  unfold sign
  split
  next q=>rw [q] at e;exact .yes e (r.literal _ (by decide))
  next q=>exact .no e q (r.literal _ (by decide))

theorem point (loc:Lines b pc (code pc) prog) (pos:atReg H.env .outer i):
    Tick C I prog (atPC σ H (pc+1)) (.step (atPC σ H (if i=0 then pc+6 else pc+2))) 6:=by
  have small:Small b (pc+1):=loc.cap.down (by change pc+1≤pc+6;omega)
  have branch:prog.getD (pc+1) (.ordinary .abort)=.branch (.reg .outer) .zero (pc+6):=loc.line 1 (by change 1<6;decide)
  have t:Tick C I prog (atPC σ H (pc+1)) (chosen (go σ (pc+1)) H i 0 (pc+6)) 6:=by
    unfold Tick Native.fetch atPC
    change Do C I (go σ (pc+1)) H (prog.getD (idx b (pc+1)).val _) _ _
    rw [idx_eq small,branch]
    exact .branch (var_read pos) zero_read
  unfold chosen at t
  by_cases e:i=0
  · rw [ite_eq_left (by omega)] at t
    rw [ite_eq_left e];exact t
  rw [ite_eq_right (by omega),show next (go σ (pc+1))=go σ (pc+2) by simp only [next,go,idx_eq small]] at t
  rw [ite_eq_right e];exact t


structure Stable (H Y:File b) : Prop where
  main:Y.main=H.main
  regs:∀z,z≠.outer→z≠.ti→Y.env z=H.env z
  other:∀v,v≠.coeff→Y.aux v=H.aux v
  read:∀x y z,Small b y→Small b z→y≠1∨z≠0→
    get Y.aux .coeff x y z=get H.aux .coeff x y z

theorem walk (loc:Lines b pc (code pc) prog) (r:Const Y.env) (limit:Small b (2*N))
  (f:Stable H Y) (stay:∀x<N,i≤x→get Y.aux .coeff x 1 0=sign H.main x)
  (u:i≤N) (pos:atReg Y.env .outer i):
    ∃Z q,Run C I prog (atPC σ Y (pc+1)) (.step (atPC σ Z (pc+6))) q ∧
      q≤90*i+6 ∧ Stable H Z ∧ ∀x<N,get Z.aux .coeff x 1 0=sign H.main x:=by
  induction i generalizing Y with
  | zero =>
    have q:=point (C:=C) (I:=I) (σ:=σ) loc pos
    rw [ite_eq_left rfl] at q
    exact ⟨Y,6,.one q,by decide,f,fun x m=>stay x m (Nat.zero_le x)⟩
  | succ i ih =>
    have room (x:Nat) (h:x≤6):Small b (pc+x):=loc.cap.down (by change pc+x≤pc+6;omega)
    have t₁:=point (C:=C) (I:=I) (σ:=σ) loc pos
    rw [ite_eq_right (Nat.succ_ne_zero i)] at t₁
    have si:Small b i:=limit.down (by omega)
    have dec:=Eval.add (h:=Y.main) (var_read pos) (var_read r.neg) (by
      rw [show ((i+1:Nat):Int)+ -1=i by omega];exact nat_fits si)
    rw [show ((i+1:Nat):Int)+ -1=i by omega] at dec
    let V₂:=save Y .outer i
    have t₂:=computeAt (J:=Y) (C:=C) (I:=I) (σ:=σ) (room 2 (by decide)) (loc.line 2 (by change 2<6;decide)) dec dec.fits
    have p₂:atReg V₂.env .outer i:=ownEnv _ _ dec.fits
    have r₂:Const V₂.env:=⟨r.one,r.neg,r.space⟩
    have val:=signAt (h:=Y.main) r₂ p₂ (limit.down (by omega))
    let V₃:=save V₂ .ti (sign Y.main i)
    have t₃:=computeAt (J:=V₂) (C:=C) (I:=I) (σ:=σ) (room 3 (by decide)) (loc.line 3 (by change 3<6;decide)) val val.fits
    have put₀:Exec Y.aux V₃.env write (put Y.aux .coeff i 1 0 (sign Y.main i)) 5:=
      .store (var_read (show atReg V₃.env .outer i from p₂))
        (var_read (show atReg V₃.env .labels (1:Nat) from r.one)) zero_read
        (var_read (ownEnv V₂ .ti val.fits))
    let V:={V₃ with aux:=put Y.aux .coeff i 1 0 (sign Y.main i)}
    have t₄:=Launch.executeAt (H:=V₃) (l:=true) (C:=C) (I:=I) (σ:=σ)
      (room 4 (by decide)) (loc.line 4 (by change 4<6;decide)) put₀
    have t₅:=jumpAt (H:=V) (C:=C) (I:=I) (σ:=σ) (dest:=pc+1) (room 5 (by decide)) (loc.line 5 (by change 5<6;decide))
    have f':Stable H V:=by
      refine ⟨f.main,?_,?_,?_⟩
      · intro z z₁ z₂;simp [V,V₃,V₂,save,bind,z₁,z₂,f.regs z z₁ z₂]
      · intro v m;rw [←f.other v m];funext a b c;simp [V,put,m]
      · intro x y z sy sz avoid
        rw [←f.read x y z sy sz avoid]
        simp only [V,get,put,idx_eq sy,idx_eq sz]
        split <;> grind
    have s':∀x<N,i≤x→get V.aux .coeff x 1 0=sign H.main x:=by
      intro x m l
      change get (put Y.aux .coeff i 1 0 (sign Y.main i)) .coeff x 1 0=_
      rw [read_put _ _ _ (limit.down (by omega)) (r.space.down (by decide)) small_zero _ _ _ val.fits]
      by_cases e:x=i
      · simp [e,f.main]
      simp [e,stay x m (by omega)]
    have r':Const V.env:=⟨r.one,r.neg,r.space⟩
    obtain ⟨Z,q,go,fee,fr,done⟩:=ih r' f' s' (by omega) p₂
    exact ⟨Z,_,.more t₁ (.more t₂ (.more t₃ (.more t₄ (.more t₅ go)))),by omega,fr,done⟩

theorem native (loc:Lines b pc (code pc) prog) (r:Const H.env) (count:atReg H.env .terms N)
    (limit:Small b (2*N)):
    ∃Z q,Run C I prog (atPC σ H pc) (.step (atPC σ Z (pc+6))) q ∧
      q≤90*N+9 ∧ Stable H Z ∧ ∀x<N,get Z.aux .coeff x 1 0=sign H.main x:=by
  let V:=save H .outer N
  have room:Small b pc:=loc.cap.down (by omega)
  have first:=computeAt (C:=C) (I:=I) (σ:=σ) (J:=H) room (loc.line 0 (by change 0<6;decide))
    (var_read count) count.fit
  have frame:Stable H V:=⟨rfl,fun z p _=>by simp [V,save,bind,p],fun _ _=>rfl,fun _ _ _ _ _ _=>rfl⟩
  have ok:Const V.env:=⟨r.one,r.neg,r.space⟩
  obtain ⟨Z,q,go,bound,f,loaded⟩:=walk (C:=C) (I:=I) (σ:=σ) loc ok limit frame
    (i:=N) (fun _ _ _=>by omega) (Nat.le_refl N) (ownEnv H .outer count.fit)
  exact ⟨Z,3+q,.more first go,by omega,f,loaded⟩

#print axioms native
end WordRAM.Native.Low32.Chrono.Spray.Sign

