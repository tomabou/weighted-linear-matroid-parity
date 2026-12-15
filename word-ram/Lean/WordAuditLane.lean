import WordAuditManifest
namespace WordAudit.Pairs.Lane
open WordRAM WordRAM.Native WordRAM.Ordinary WordRAM.Native.Low32 Lean.Grind
open WordWide (lit)
open WordBootAuxCPU (atPC inst leAt jumpAt)
open WordBootGate (captureAt save captured)
open WordBootCursor (bump addAt bump_other bump_read write_other write_read write)
open Probe (Lines index)
open PeelArray (Block)
set_option maxHeartbeats 960000
set_option maxRecDepth 5600
set_option linter.unusedSectionVars false
variable {F:Type} [Lean.Grind.Field F] [DecidableEq F] {b f pc v p i j k N q r z y:Nat}
  {C:Codec F f} {I:InputROM b f} {σ τ υ:State b f} {H Y:File b} {prog:List Code}
  {a d:Expr} {m n:Int} {xs:List Nat}

def value:=Expr.load .gram (lit 8) (lit 26) (.reg .ti)
def test (v:Nat):=Expr.add value (lit (-(v:Int)))
def code (pc v:Nat):List Code:=
  [.ordinary (.le (.reg 19) (.reg 11) (pc+10)),.capture .ti (.reg 11),
   .branch (test (v-1)) .zero (pc+8),.ordinary (.jump (pc+4)),
   .branch (test v) .zero (pc+6),.ordinary (.jump (pc+8)),
   .ordinary (.mov (.ptr 26) (.reg 11)),.ordinary (.inc (.reg 26) (.reg 26)),
   .ordinary (.inc (.reg 11) (.reg 11)),.ordinary (.jump pc)]

theorem branchAt (room:Small b pc) (op:prog.getD pc (.ordinary .abort)=.branch a d z)
    (left:Eval H.main H.env a m q) (right:Eval H.aux H.env d n r):
    Native.Tick C I prog (atPC σ H pc) (.step (atPC σ H (if m<0 ∨ (m=0 ∧ n≤0) then z else pc+1))) (q+r+4):=by
  have ev:=Do.branch (C:=C) (I:=I) (σ:=go σ pc) (H:=H) (target:=z) left right
  unfold Native.chosen at ev
  unfold Native.Tick Native.fetch atPC
  change Do C I (go σ pc) H (prog.getD (idx b pc).val _) _ _
  rw [idx_eq room,op]
  split
  · rw [ite_eq_left (by omega)] at ev
    exact ev
  rw [ite_eq_right (by omega)] at ev
  have e:next (go σ pc)=go σ (pc+1):=by simp only [next,go,idx_eq room]
  rw [e] at ev
  exact ev

def act (w:Int) (v:Nat) (pc:Nat):=if w=v then pc+6 else pc+8
theorem decideAt (L:Lines b pc (code pc v) prog) (small:1≤v ∧ v≤2)
    (c:Const H.env) (eq:index σ 11=i)
    (ok:0≤get H.main .gram 8 26 i ∧ get H.main .gram 8 26 i≤2) :
    let A:=save H .ti i
    ∃q,Run C I prog (atPC σ H (pc+1)) (.step
      (atPC σ A (act (get H.main .gram 8 26 i) v pc))) q ∧ q≤170:=by
  let A:=save H .ti i
  have c':Const A.env:=⟨c.one,c.neg,c.space⟩
  have reg:atReg A.env .ti i:=by
    have s:Small b i:=eq ▸ (σ.ix (idx b 11)).isLt
    exact one_bound s
  have e:Eval A.main A.env value (get H.main .gram 8 26 i) 72:=
    .load (c'.literal 8 (by decide)) (c'.literal 26 (by decide)) (var_read reg)
  have room:Small b (pc+10):=L.cap
  have check (z:Nat) (le:z≤2) :
      Eval A.main A.env (test z) (get H.main .gram 8 26 i + (-(z:Int))) (72+(1+2*z)+1):=by
    have s:Fits b (get H.main .gram 8 26 i+(-(z:Int))):=c.space.down (by omega)
    have l:=c'.literal (h:=A.main) (-(z:Int)) (by omega)
    simp only [Int.natAbs_neg,Int.natAbs_natCast] at l
    exact .add e l s
  have cap:=captureAt (C:=C) (I:=I) (σ:=σ) (H:=H) (dst:=.ti) (a:=.reg 11)
    (room.down (show pc+1≤pc+10 by omega)) (L.line 1 (show 1<10 by decide))
  rw [show labelAt σ (.reg 11)=i from eq] at cap
  have lo:=branchAt (C:=C) (I:=I) (σ:=σ) (H:=A) (z:=pc+8)
    (room.down (show pc+2≤pc+10 by omega)) (L.line 2 (show 2<10 by decide)) (check (v-1) (by omega)) Eval.zero
  unfold act
  split at lo
  · rw [ite_eq_right (by omega)]
    exact ⟨_,.more cap (.one lo),by omega⟩
  have goNext:=jumpAt (C:=C) (I:=I) (σ:=σ) (H:=A) (dest:=pc+4)
    (room.down (show pc+3≤pc+10 by omega)) (L.line 3 (show 3<10 by decide))
  have hi:=branchAt (C:=C) (I:=I) (σ:=σ) (H:=A) (z:=pc+6)
    (room.down (show pc+4≤pc+10 by omega)) (L.line 4 (show 4<10 by decide)) (check v small.2) Eval.zero
  split at hi
  · rw [ite_eq_left (by omega)]
    exact ⟨_,.more cap (.more lo (.more goNext (.one hi))),by omega⟩
  have skip:=jumpAt (C:=C) (I:=I) (σ:=σ) (H:=A) (dest:=pc+8)
    (room.down (show pc+5≤pc+10 by omega)) (L.line 5 (show 5<10 by decide))
  rw [ite_eq_right (by omega)]
  exact ⟨_,.more cap (.more lo (.more goNext (.more hi (.one skip)))),by omega⟩

#print axioms decideAt
end WordAudit.Pairs.Lane
