import WordFieldTrieRun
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


structure Lane where
  count:Expr
  cell:Expr

def chute (lane:Lane) (pc:Nat) : List Code :=
  [.lit .ti 0,
   .branch (.add lane.count (.mul (.reg .scale) (.reg .ti))) .zero (pc+24),
   .compute false .old lane.cell] ++route (pc+3)++
  [.ordinary (.mov (.ptr 23) (.reg 24)),
   .ordinary (.inc (.reg 23) (.reg 23)),
   .compute false .ti (advance .ti),
   .branch .zero .zero (pc+1)]

variable {w:Lane} {J B:Nat} {v:Nat→Nat}

theorem convertSite (L:Lines b pc (chute w pc) code) : Lines b (pc+3) (route (pc+3)) code := by
  have fit:Small b (pc+24):=L.cap
  refine ⟨fit.down (show pc+3+17≤pc+24 by omega),?_⟩
  intro j m
  change j<17 at m
  rw [Nat.add_assoc,L.line _ (show 3+j<24 by omega)]
  rw [Nat.add_comm 3 j]
  simp only [chute,List.cons_append,List.nil_append,List.getD,List.getElem?_cons_succ,
    List.getElem?_append_left (show j<(route (pc+3)).length from m)]

def Here (p a:Nat) (w:Lane) (op:Code) := a<24 ∧ (chute w p).getD a (.ordinary .abort)=op

theorem fetchAt (L:Lines b pc (chute w pc) code) (found:Here pc a w op) (atPc:σ.pc.val=pc+a) :
    fetch code σ=op:=by unfold fetch;rw [atPc,L.line _ found.1,found.2]

structure Outside (B n:Nat) (σ τ:State b f) (S U:File b) : Prop where
  keep : ∀j,Small b j→j≠23→j≠24→(j<B ∨ B+n≤j)→index τ j=index σ j
  data : τ.data=σ.data
  out : τ.out=σ.out
  signed : ∀j,j≠.ti→j≠.old→j≠.outer→j≠.inner→U.env j=S.env j
  main : U.main=S.main
  aux : U.aux=S.aux

theorem Outside.join (a:Outside B n σ τ S U) (b:Outside B n τ υ U V) : Outside B n σ υ S V :=
  ⟨fun j l x y z=>(b.keep j l x y z).trans (a.keep j l x y z),b.data.trans a.data,b.out.trans a.out,
    fun j l x y z=>(b.signed j l x y z).trans (a.signed j l x y z),b.main.trans a.main,b.aux.trans a.aux⟩

structure Column (h:Mem b) (w:Lane) (N n:Nat) (v:Nat→Nat) (J:Nat) : Prop where
  size:n≤N
  small:∀i<n,v i<N
  readCount:∀ρ:Env b,Const ρ→atReg ρ .terms N→∃q,Eval h ρ w.count n q∧q≤J
  readValue:∀ρ:Env b,Const ρ→atReg ρ .terms N→∀i<n,atReg ρ .ti i→∃q,Eval h ρ w.cell (v i) q∧q≤J

structure Along (P B N i:Nat) (σ:State b f) (S:File b) : Prop where
  tree:Tree P N σ
  beginAt:index σ 25=P
  secure:P+2*N≤B
  limit:Small b (B+N)
  wide:Small b (4*N)
  cur:index σ 23=B+i
  dim:atReg S.env .terms N
  one:Const S.env
  atI:atReg S.env .ti i

theorem testValue (c:Along P B N i σ S) (src:Column S.main w N n v J) :
    ∃q,Eval S.main S.env (.add w.count (.mul (.reg .scale) (.reg .ti))) ((n:Int)+ -1*i) q ∧ q≤J+4 := by
  obtain ⟨q,r,le⟩:=src.readCount S.env c.one c.dim
  have size:=src.size
  have si:=c.atI.small
  have sn:=c.wide
  unfold Small at si sn
  exact ⟨_,.add r (.mul (var_read c.one.neg) (var_read c.atI) (by unfold Fits;omega))
    (by unfold Fits;omega),by omega⟩

theorem convertOne (L:Lines b pc (chute w pc) code) (atPc:σ.pc.val=pc+1)
    (c:Along P B N i σ S) (src:Column S.main w N n v J) (ok:i<n) :
    ∃τ U q,Run C I code ⟨σ,S⟩ (.step ⟨τ,U⟩) q ∧ q≤2*J+11+costAt N ∧ τ.pc.val=pc+20 ∧
      index τ 24=v i ∧ (∀j,Small b j→j≠24→index τ j=index σ j) ∧
      Outside B n σ τ S U ∧ Along P B N i τ U := by
  obtain ⟨q,ev,l⟩:=testValue c src
  have cap:Small b (pc+24):=L.cap
  have test:Tick C I code ⟨σ,S⟩ (.step ⟨next σ,S⟩) (q+1+4):=by
    have eq:=Do.branch (C:=C) (I:=I) (σ:=σ) (H:=S) (target:=pc+24) ev Eval.zero
    unfold chosen at eq
    rw [ite_eq_right (by omega)] at eq
    unfold Tick;rw [fetchAt L ⟨by decide,rfl⟩ atPc];exact eq
  obtain ⟨r,load,bill⟩:=src.readValue _ c.one c.dim i ok c.atI
  let Y:=setReg S .old (v i)
  have step:Tick C I code ⟨next σ,S⟩ (.step ⟨next (next σ),Y⟩) (r+2):=by
    unfold Tick
    have pos:(next σ).pc.val=pc+2:=nextpc atPc (cap.down (by omega))
    rw [fetchAt L ⟨by decide,rfl⟩ pos]
    exact Do.compute load load.fits
  have pos:(next (next σ)).pc.val=pc+3:=nextpc (nextpc atPc (cap.down (by omega))) (cap.down (by omega))
  have fresh:Tree P N (next (next σ)):=⟨c.tree.low,c.tree.room,c.tree.node,c.tree.leaf⟩
  have a:Const Y.env:=⟨c.one.one,c.one.neg,c.one.space⟩
  obtain ⟨τ,U,k,run,le,p,h,f,t⟩:=convert (C:=C) (I:=I) (S:=Y) (convertSite L) pos fresh a c.wide
    (one_bound (c.wide.down (Nat.le_trans (Nat.le_of_lt (src.small _ ok)) (by omega)))) c.dim (src.small _ ok) c.beginAt
  have keep:∀j,j≠.old→j≠.outer→j≠.inner→U.env j=S.env j:=by
    intro j x y z
    rw [f.signed _ y z];simp only [Y,setReg,bind,ite_eq_right x]
  refine ⟨_,_,_,.more test (.more step run),by omega,p,h,f.keep,
    ⟨fun j b _ n _=>f.keep j b n,f.data,f.out,fun _ _=>keep _,f.main,f.aux⟩,t,
    (f.keep _ (a.space.down (by decide)) (by decide)).trans c.beginAt,c.secure,c.limit,c.wide,
    (f.keep _ (a.space.down (by decide)) (by decide)).trans c.cur,?_,⟨?_,?_,a.space⟩,?_⟩
  all_goals unfold atReg;rw [keep _ (by decide) (by decide) (by decide)]
  · exact c.dim
  · exact c.one.one
  · exact c.one.neg
  exact c.atI

#print axioms convertOne
end WordRAM.Native.Low32.Flat.Trie
