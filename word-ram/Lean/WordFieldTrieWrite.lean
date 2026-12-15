import WordFieldTrieLane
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

theorem cell (hi:Small b i) (hk:Small b k) :
    index (si σ (.ptr 23) k) i = if i=index σ 23 then k else index σ i := by
  have ptr : socket σ (.ptr 23)=idx b (index σ 23):=Fin.ext (idx_eq (σ.ix (idx b 23)).isLt).symm
  simp only [index,si,ParityMachine.put,ptr]
  have eq:idx b i=idx b (index σ 23) ↔ i=index σ 23:=by
    rw [Fin.ext_iff,idx_eq hi,idx_eq (show Small b (index σ 23) from (σ.ix (idx b 23)).isLt)]
  change (if idx b i = idx b (index σ 23) then idx b k else σ.ix (idx b i)).val =
    if i=index σ 23 then k else index σ i
  by_cases e:i=index σ 23
  · rw [ite_eq_left (eq.mpr e),ite_eq_left e,idx_eq hk]
  rw [ite_eq_right (mt eq.mp e),ite_eq_right e]
  rfl

theorem send (L:Lines b pc (chute w pc) code) (atPc:σ.pc.val=pc+20)
    (c:Along P B N i σ S) (ok:i<n) (fit:n≤N) (x:index σ 24=k) (small:k<N) :
    ∃τ U,Run C I code ⟨σ,S⟩ (.step ⟨τ,U⟩) 13 ∧ τ.pc.val=pc+1 ∧
      Outside B n σ τ S U ∧ Along P B N (i+1) τ U ∧
      ∀j,Small b j→j≠23→index τ j=if j=B+i then k else index σ j := by
  have cap:Small b (pc+24):=L.cap
  have lo:=c.tree.low
  have secure:=c.secure
  have ht:Small b k:=c.wide.down (by omega)
  let A:=si σ (.ptr 23) (index σ 24)
  let H:=set A 23 (index A 23+1)
  let τ:=go (next H) (pc+1)
  let U:=setReg S .ti (i+1:Nat)
  have p21:A.pc.val=pc+21:=nextpc atPc (cap.down (by omega))
  have p22:H.pc.val=pc+22:=setpc p21 (cap.down (by omega))
  have p23:(next H).pc.val=pc+23:=nextpc p22 (cap.down (by omega))
  have a:Tick C I code ⟨σ,S⟩ (.step ⟨A,S⟩) 1:=
    L.issue (i:=20) (op:=.mov (.ptr 23) (.reg 24)) (show 20<24 by decide) atPc rfl rfl
  have h:Tick C I code ⟨A,S⟩ (.step ⟨H,S⟩) 1:=
    L.issue (i:=21) (op:=.inc (.reg 23) (.reg 23)) (show 21<24 by decide) p21 rfl rfl
  have size:Small b (i+1):=c.wide.down (by omega)
  have g:Tick C I code ⟨H,S⟩ (.step ⟨next H,U⟩) 5:=by
    unfold Tick
    rw [fetchAt L ⟨by decide,rfl⟩ p22]
    exact Do.compute (bump c.one c.atI size) (nat_fits size)
  have z:Tick C I code ⟨next H,U⟩ (.step ⟨τ,U⟩) 6:=by
    unfold Tick
    rw [fetchAt L ⟨by decide,rfl⟩ p23]
    have ev:=Do.branch (C:=C) (I:=I) (σ:=next H) (H:=U) (target:=pc+1) Eval.zero Eval.zero
    unfold chosen at ev;rw [ite_eq_left (by decide)] at ev;exact ev
  have stay (j:Nat) (sj:Small b j) : index A j=if j=B+i then k else index σ j:=by
    unfold A;rw [x,cell sj ht,c.cur]
  have effect (j:Nat) (sj:Small b j) (ne:j≠23) :
      index τ j=if j=B+i then k else index σ j :=
    (set_index (σ:=A) (k:=index A 23+1) sj (c.one.space.down (show 23≤66 by decide)) ne).trans (stay j sj)
  have cur:index τ 23=B+(i+1):=by
    have v:index A 23=B+i:=by rw [stay _ (c.one.space.down (by decide)),ite_eq_right (by omega),c.cur]
    change index (set A 23 _) 23=_
    rw [v,set_ok (c.limit.down (by omega)),Nat.add_assoc]
  have fr:Outside B n σ τ S U:=by
    refine ⟨?_,rfl,rfl,?_,rfl,rfl⟩
    · intro j hj ne _ o;rw [effect _ hj ne,ite_eq_right (by omega)]
    intro j hj _ _ _;simp only [U,setReg,bind,ite_eq_right hj]
  have tree:Tree P N τ:=by
    refine ⟨lo,c.tree.room,?_,?_⟩
    · intro j hj
      rw [effect _ (c.tree.room.down (by omega)) (by omega),ite_eq_right (by omega),c.tree.node _ hj]
    intro j hj
    rw [effect _ (c.tree.room.down (by omega)) (by omega),ite_eq_right (by omega),c.tree.leaf _ hj]
  refine ⟨_,_,.more (q:=12) a (.more (q:=11) h (.more g (.one z))),
    idx_eq (cap.down (by omega)),fr,⟨tree,?_,c.secure,c.limit,c.wide,cur,c.dim,
    ⟨c.one.one,c.one.neg,c.one.space⟩,one_bound size⟩,effect⟩
  rw [effect _ (c.one.space.down (by decide)) (by decide),ite_eq_right (by omega),c.beginAt]

#print axioms send
end WordRAM.Native.Low32.Flat.Trie
