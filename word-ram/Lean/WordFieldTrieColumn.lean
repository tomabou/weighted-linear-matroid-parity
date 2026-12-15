import WordFieldTrieWrite
namespace WordRAM.Native.Low32.Flat.Trie
open WordWide (lit)
open Ordinary Lean.Grind Freeze ParityCode
set_option maxHeartbeats 1400000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false
variable {F:Type} [Field F] [DecidableEq F] {b f i n d r j k l:Nat}
  {C:Codec F f} {I:InputROM b f} {σ τ υ:State b f} {code:List Code} {h:Mem b} {ρ:Env b}
open Probe (Lines set index set_ok set_index setpc nextpc)
variable {pc q cost P N a c t:Nat} {S U V:File b}
         {op:Code} {reg:Reg} {expr:Expr} {z:Int}


variable {w:Lane} {J B:Nat} {v:Nat→Nat}

structure Head (P B N:Nat) (σ:State b f) (S:File b) : Prop where
  tree:Tree P N σ
  beginAt:index σ 25=P
  secure:P+2*N≤B
  limit:Small b (B+N)
  wide:Small b (4*N)
  cur:index σ 23=B
  dim:atReg S.env .terms N
  one:Const S.env

def perCell (J N:Nat) := 2*J+24+costAt N

theorem prefixAt (L:Lines b pc (chute w pc) code) (atPc:σ.pc.val=pc)
    (c:Head P B N σ S) (src:Column S.main w N n v J) (ok:i≤n) :
    ∃τ U q,Run C I code ⟨σ,S⟩ (.step ⟨τ,U⟩) q ∧ q≤1+i*perCell J N ∧ τ.pc.val=pc+1 ∧
      Outside B n σ τ S U ∧ Along P B N i τ U ∧ ∀j<i,index τ (B+j)=v j := by
  have cap:Small b (pc+24):=L.cap
  induction i with
  | zero =>
    let Y:=setReg S .ti 0
    have h:Tick C I code ⟨σ,S⟩ (.step ⟨next σ,Y⟩) 1:=by
      unfold Tick
      rw [fetchAt L (a:=0) (op:=.lit .ti 0) ⟨by decide,rfl⟩ atPc]
      exact .lit _ fits_zero
    refine ⟨_,_,_,.one h,by omega,nextpc atPc (cap.down (by omega)),
      ⟨fun _ _ _ _ _=>rfl,rfl,rfl,?_,rfl,rfl⟩,
      ⟨⟨c.tree.low,c.tree.room,c.tree.node,c.tree.leaf⟩,c.beginAt,c.secure,c.limit,c.wide,c.cur,c.dim,
      ⟨c.one.one,c.one.neg,c.one.space⟩,one_bound small_zero⟩,by simp⟩
    intro j ne _ _ _
    simp only [Y,setReg,bind,ite_eq_right ne]
  | succ i ih=>
    obtain ⟨A,Y,q,r,l,p,f,y,t⟩:=ih (by omega)
    have same:Column Y.main w N n v J:=by rw [f.main];exact src
    obtain ⟨B',Z,q',r',l',p',x,fix,g,z⟩:=convertOne (C:=C) (I:=I) L p y same ok
    obtain ⟨D,U,done,atEnd,e,u,effect⟩:=send (C:=C) (I:=I) L p' z ok src.size x (src.small _ ok)
    refine ⟨_,_,_,(r.append r').append done,?_,atEnd,(f.join g).join e,u,?_⟩
    · rw [Nat.succ_mul]
      unfold perCell at *;omega
    intro j hj
    have sec:=c.secure
    have max:=c.tree.low
    have len:=src.size
    have small:=c.limit.down (show B+j≤B+N by omega)
    rw [effect _ small (by omega)]
    by_cases eq:j=i
    · subst j;simp
    rw [ite_eq_right (by omega),fix _ small (by omega),t _ (by omega)]

def charge (J N n:Nat) := J+10+n*perCell J N

theorem writeColumn (L:Lines b pc (chute w pc) code) (atPc:σ.pc.val=pc)
    (c:Head P B N σ S) (src:Column S.main w N n v J) :
    ∃τ U q,Run C I code ⟨σ,S⟩ (.step ⟨τ,U⟩) q ∧ q≤charge J N n ∧ τ.pc.val=pc+24 ∧
      Outside B n σ τ S U ∧ Along P B N n τ U ∧ ∀j<n,index τ (B+j)=v j := by
  obtain ⟨A,Y,q,r,l,p,f,y,t⟩:=prefixAt (C:=C) (I:=I) L atPc c src (Nat.le_refl _)
  have same:Column Y.main w N n v J:=by rw [f.main];exact src
  obtain ⟨k,e,v⟩:=testValue y same
  let τ:=go A (pc+24)
  have done:Tick C I code ⟨A,Y⟩ (.step ⟨τ,Y⟩) (k+1+4):=by
    unfold Tick
    rw [fetchAt L ⟨by decide,rfl⟩ p]
    have ev:=Do.branch (C:=C) (I:=I) (σ:=A) (H:=Y) (target:=pc+24) e Eval.zero
    unfold chosen at ev;rw [ite_eq_left (by omega)] at ev;exact ev
  exact ⟨_,_,_,r.append (.one done),by unfold charge;omega,idx_eq L.cap,
    ⟨f.keep,f.data,f.out,f.signed,f.main,f.aux⟩,
    ⟨⟨y.tree.low,y.tree.room,y.tree.node,y.tree.leaf⟩,y.beginAt,y.secure,y.limit,y.wide,y.cur,y.dim,y.one,y.atI⟩,t⟩

#print axioms writeColumn
end WordRAM.Native.Low32.Flat.Trie
