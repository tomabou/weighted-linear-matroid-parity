import WordAuditBeacon
namespace WordRAM.Native.Low32.Flat.Switch
open WordWide (lit)
open Ordinary Lean.Grind Freeze
set_option maxHeartbeats 500000
set_option maxRecDepth 3600
set_option linter.unusedSectionVars false
variable {F:Type} [Field F] [DecidableEq F] {b f i n d r j k l:Nat}
  {C:Codec F f} {I:InputROM b f} {σ:State b f} {code:List Code} {h old a y:Mem b} {ρ:Env b}
open Probe (Lines set index set_ok set_index setpc nextpc)
variable {pc q cost:Nat} {S U V:File b}

def unpack (pc:Nat) : List Code :=
  [.ordinary (.lit (.reg 16) 0),.branch (.reg .ti) .zero (pc+5),
   .ordinary (.inc (.reg 16) (.reg 16)),.compute false .ti (.add (.reg .ti) (.reg .scale)),
   .ordinary (.jump (pc+1))]

structure Fixed (σ τ:State b f) : Prop where
  untouched:∀i,Small b i→i≠16→index τ i=index σ i
  data:τ.data=σ.data
  out:τ.out=σ.out

theorem spread (loc:Lines b pc (unpack pc) code) (start:σ.pc.val=pc+1) (room:Small b 16)
    (small:Small b (index σ 16+n)) (amount:atReg S.env .ti n) (neg:atReg S.env .scale (-1)) :
    ∃τ Y,Run C I code ⟨σ,S⟩ (.step ⟨τ,Y⟩) (13*n+6) ∧
      τ.pc.val=pc+5 ∧ Fixed σ τ ∧ index τ 16=index σ 16+n ∧ Y.main=S.main ∧ Y.aux=S.aux:=by
  have cap:Small b (pc+5):=loc.cap
  induction n generalizing σ S with
  | zero =>
    have ev:=Do.branch (C:=C) (I:=I) (σ:=σ) (H:=S) (target:=pc+5)
      (var_read amount) Eval.zero
    unfold chosen at ev
    rw [ite_eq_left (by decide)] at ev
    refine ⟨go σ (pc+5),S,.one ?_,idx_eq cap,⟨fun _ _ _=>rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
    unfold Tick fetch
    dsimp only
    rw [start,loc.line 1 (show 1<5 by decide)]
    exact ev
  | succ n ih =>
    let τ:=set (next σ) 16 (index σ 16+1)
    let υ:=go (next τ) (pc+1)
    let Y:=setReg S .ti n
    have test:Tick C I code ⟨σ,S⟩ (.step ⟨next σ,S⟩) 6:=by
      have ev:=Do.branch (C:=C) (I:=I) (σ:=σ) (H:=S) (target:=pc+5)
        (var_read amount) Eval.zero
      unfold chosen at ev
      rw [ite_eq_right (by omega)] at ev
      unfold Tick fetch
      dsimp only
      rw [start,loc.line 1 (show 1<5 by decide)]
      exact ev
    have p2:(next σ).pc.val=pc+2:=nextpc start (cap.down (by omega))
    have p3:τ.pc.val=pc+3:=setpc p2 (cap.down (by omega))
    have p4:(next τ).pc.val=pc+4:=nextpc p3 (cap.down (by omega))
    have a:Tick C I code ⟨next σ,S⟩ (.step ⟨τ,S⟩) 1:=
      loc.issue (i:=2) (op:=.inc (.reg 16) (.reg 16)) (show 2<5 by decide) p2 rfl rfl
    have d:Tick C I code ⟨τ,S⟩ (.step ⟨next τ,Y⟩) 5:=by
      have decrem:Eval S.main S.env (.add (.reg .ti) (.reg .scale)) n 3:=by
        have eq:((n+1:Nat):Int)+(-1)=n:=by omega
        rw [←eq]
        exact .add (var_read amount) (var_read neg) (eq.symm ▸ nat_fits (small.down (by omega)))
      unfold Tick fetch
      dsimp only
      rw [p3,loc.line 3 (show 3<5 by decide)]
      exact Do.compute decrem decrem.fits
    have c:Tick C I code ⟨next τ,Y⟩ (.step ⟨υ,Y⟩) 1:=
      loc.issue (i:=4) (op:=.jump (pc+1)) (show 4<5 by decide) p4 rfl rfl
    have eq:index υ 16=index σ 16+1:=set_ok (small.down (by omega))
    have step:Run C I code ⟨σ,S⟩ (.step ⟨υ,Y⟩) 13:=.more (q:=7) test
      (.more (q:=6) a (.more d (.one c)))
    have v:atReg Y.env .ti n:=one_bound (small.down (by omega))
    obtain ⟨t,U,run,pos,frame,eq',main,aux⟩:=ih (σ:=υ) (idx_eq (cap.down (by omega)))
      (by rw [eq];exact small.down (by omega)) v neg
    rw [show 13*(n+1)+6=13+(13*n+6) by omega]
    exact ⟨_,_,step.append run,pos,⟨fun i si ne=>(frame.untouched i si ne).trans
      (set_index si room ne),frame.data,frame.out⟩,by omega,main,aux⟩

theorem run (loc:Lines b pc (unpack pc) code) (start:σ.pc.val=pc) (room:Small b 16)
    (amount:atReg S.env .ti n) (neg:atReg S.env .scale (-1)) :
    ∃τ Y,Run C I code ⟨σ,S⟩ (.step ⟨τ,Y⟩) (13*n+7) ∧
      τ.pc.val=pc+5 ∧ Fixed σ τ ∧ index τ 16=n ∧ Y.main=S.main ∧ Y.aux=S.aux:=by
  let A:=set σ 16 0
  have a:Tick C I code ⟨σ,S⟩ (.step ⟨A,S⟩) 1:=
    loc.issue (i:=0) (op:=.lit (.reg 16) 0) (show 0<5 by decide) start rfl rfl
  have cap:Small b (pc+5):=loc.cap
  have e:index A 16=0:=set_ok small_zero
  obtain ⟨t,U,r,pos,fr,eq,main,aux⟩:=spread (C:=C) (I:=I) (σ:=A) loc
    (setpc start (cap.down (by omega))) room (by rw [e,Nat.zero_add];exact amount.small) amount neg
  rw [show 13*n+7=1+(13*n+6) by omega]
  exact ⟨_,_,.more a r,pos,⟨fun i si ne=>(fr.untouched i si ne).trans (set_index si room ne),
    fr.data,fr.out⟩,by omega,main,aux⟩

#print axioms run
end WordRAM.Native.Low32.Flat.Switch
