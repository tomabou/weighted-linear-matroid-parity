import WordFieldTrieRun
namespace WordRAM.Native.Low32.Flat.Trie.Band
open WordWide (lit)
open Ordinary Lean.Grind Freeze ParityCode
set_option maxHeartbeats 1400000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false
variable {F:Type} [Field F] [DecidableEq F] {b f i n d r j k l:Nat}
  {C:Codec F f} {I:InputROM b f} {σ τ υ:State b f} {code:List Code} {h:Mem b} {ρ:Env b}
open Probe (Lines set index set_ok set_index setpc nextpc)
variable {pc q cost P N a c t K:Nat} {S U V:File b}
         {op:Code} {reg:Reg} {expr:Expr} {z:Int}


structure Tree (P N K:Nat) (σ:State b f) : Prop where
  low : 42≤P
  room : Small b (P+2*N)
  node : ∀i<N,index σ (P+i)=P+2*i
  leaf : ∀i<N,index σ (P+N+i)=K+i

theorem Tree.keep (p:Tree P N K σ) (r:Fixed σ τ S U) : Tree P N K τ := by
  have lo:=p.low
  refine ⟨lo,p.room,?_,?_⟩
  · intro j m
    exact (r.keep _ (p.room.down (by omega)) (by omega)).trans (p.node _ m)
  intro j m
  exact (r.keep _ (p.room.down (by omega)) (by omega)).trans (p.leaf _ m)

theorem splitAt (loc:Lines b pc (route pc) code) (tr:Tree P N K σ)
    (s:Scale S.env t (2*n)) (h:t<2*n) (node:i<N) (ptr:index σ 24=P+i) :
    ∃τ U j k q,Trip C I code pc 8 8 σ τ S U q ∧ q≤42 ∧ Scale U.env k n ∧
      index τ 24=P+j ∧ Fixed σ τ S U ∧ k<n ∧
      (j=2*i ∧ k=t ∨ j=2*i+1 ∧ k+n=t) := by
  have u:atReg S.env .labels (1:Nat):=s.one
  have a:Trip C I code pc 8 9 σ σ S S 10:=
    pass loc (c:=16) ⟨by decide,rfl⟩ (test s.toConst s.unit u) (by omega)
  let Y:=setReg S .inner n
  have g:Trip C I code pc 9 10 σ σ S Y 7:=putAt loc ⟨by decide,rfl⟩ (quot s)
  let A:=set σ 24 (index σ (index σ 24))
  have r:Trip C I code pc 10 11 σ A Y Y 1:=followAt loc ⟨by decide,rfl⟩
  have adr:index A 24=P+2*i:=by
    unfold A;rw [ptr,tr.node _ node,set_ok (tr.room.down (by omega))]
  have y:Scale Y.env t n:=⟨⟨s.one,s.neg,s.space⟩,s.target,one_bound (s.unit.small.down (by omega))⟩
  have frame : Fixed σ A S Y :=
    (Fixed.env σ S n .inner (.inr rfl)).join (Fixed.cpu (s.space.down (by decide)) _ _ _)
  by_cases left:t<n
  · have cmp:Trip C I code pc 11 12 A A Y Y 10:=
      pass loc (c:=13) ⟨by decide,rfl⟩ (test y.toConst y.unit y.target) (by omega)
    have endL:Trip C I code pc 12 8 A A Y Y 6:=take loc ⟨by decide,rfl⟩ Eval.zero (by decide)
    exact ⟨_,_,2*i,t,_,((((a.join g).join r).join cmp).join endL),by decide,y,adr,frame,left,.inl ⟨rfl,rfl⟩⟩
  have cmp:Trip C I code pc 11 13 A A Y Y 10:=
    take loc ⟨by decide,rfl⟩ (test y.toConst y.unit y.target) (by omega)
  let Z:=setReg Y .outer (t-n:Nat)
  have sub:Trip C I code pc 13 14 A A Y Z 7:=
    putAt loc ⟨by decide,rfl⟩ (gapNat y.toConst y.target y.unit (by omega))
  let B:=set A 24 (index A 24+1)
  have step:Trip C I code pc 14 15 A B Z Z 1:=advanceAt loc ⟨by decide,rfl⟩
  have endR:Trip C I code pc 15 8 B B Z Z 6:=take loc ⟨by decide,rfl⟩ Eval.zero (by decide)
  have z:Scale Z.env (t-n) n:=⟨⟨y.one,y.neg,y.space⟩,one_bound (s.target.small.down (by omega)),y.unit⟩
  have fr:Fixed A B Y Z:=(Fixed.env _ _ _ _ (.inl rfl)).join
    (Fixed.cpu (s.space.down (by decide)) _ _ _)
  refine ⟨_,_,2*i+1,t-n,_,((((((a.join g).join r).join cmp).join sub).join step).join endR),
    by decide,z,?_,frame.join fr,by omega,.inr ⟨rfl,by omega⟩⟩
  unfold B
  rw [adr,set_ok (tr.room.down (by omega)),Nat.add_assoc]

theorem down (loc:Lines b pc (route pc) code) (tr:Tree P N K σ)
    (s:Scale S.env t (2^d)) (h:t<2^d) (goal:i*2^d+t=N+k)
    (ok:k<N) (ptr:index σ 24=P+i) :
    ∃τ U q,Trip C I code pc 8 17 σ τ S U q ∧ q≤42*d+11 ∧ index τ 24=K+k ∧ Fixed σ τ S U := by
  induction d generalizing σ S i t with
  | zero=>
    simp only [Nat.pow_zero,Nat.mul_one] at h goal s
    have a:Trip C I code pc 8 16 σ σ S S 10:=
      take loc ⟨by decide,rfl⟩ (test s.toConst s.unit (show atReg S.env .labels (1:Nat) from s.one))
        (by omega)
    let A:=set σ 24 (index σ (index σ 24))
    have r:Trip C I code pc 16 17 σ A S S 1:=followAt loc ⟨by decide,rfl⟩
    refine ⟨A,_,_,a.join r,by decide,?_,Fixed.cpu (s.space.down (by decide)) _ _ _⟩
    have eq:index σ 24=P+N+k:=by omega
    unfold A;rw [eq,tr.leaf _ ok,set_ok (show Small b (K+k) from (tr.leaf _ ok) ▸ (σ.ix (idx b (P+N+k))).isLt)]
  | succ d ih=>
    rw [Nat.pow_succ,Nat.mul_comm _ 2] at s h goal
    have low:N>i:=by
      have v:=Nat.le_mul_of_pos_right (2*i) (Nat.two_pow_pos d)
      rw [←Nat.mul_assoc,Nat.mul_comm i 2] at goal
      omega
    obtain ⟨A,U,j,t',q,r,bnd,v,adr,fr,lt,how⟩:=splitAt (C:=C) (I:=I) loc tr s h low ptr
    have next:j*2^d+t'=N+k:=by
      rw [←Nat.mul_assoc,Nat.mul_comm i 2] at goal
      rcases how with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact goal
      rw [Nat.succ_mul];omega
    obtain ⟨B,V,z,r',l,o,f⟩:=ih (tr.keep fr) v lt next adr
    exact ⟨_,_,_,r.join r',by omega,o,fr.join f⟩

theorem convert (loc:Lines b pc (route pc) code) (atPc:σ.pc.val=pc) (tr:Tree P N K σ)
    (a:Const S.env) (wide:Small b (4*N)) (key:atReg S.env .old k)
    (dim:atReg S.env .terms N) (ok:k<N) (base:index σ 25=P) :
    ∃τ U q,Run C I code ⟨σ,S⟩ (.step ⟨τ,U⟩) q ∧ q≤costAt N ∧ τ.pc.val=pc+17 ∧
      index τ 24=K+k ∧ Fixed σ τ S U ∧ Tree P N K τ := by
  let d:=(N+k).log2
  have low : 2^d≤N+k:=Nat.log2_self_le (by omega)
  have high : N+k<2^(d+1):=(Nat.log2_lt (by omega)).mp (by change d<d+1;omega)
  have final : d≤(2*N).log2:=by
    have h : 2*N<2^((2*N).log2+1):=(Nat.log2_lt (by omega)).mp (by omega)
    have b : (N+k).log2<(2*N).log2+1:=(Nat.log2_lt (by omega)).mpr (by omega)
    exact Nat.le_of_lt_succ b
  obtain ⟨A,Y,x,s,v,fr⟩:=start (C:=C) (I:=I) loc a wide key dim ok base tr.room
  obtain ⟨B,Z,q,r,l,e,f⟩:=down (C:=C) (I:=I) loc (tr.keep fr) s
    (by rw [Nat.pow_succ] at high;change N+k-2^d<2^d;omega)
    (i:=1) (by rw [Nat.one_mul];change 2^d+(N+k-2^d)=N+k;omega) ok v
  have all:=x.join r
  unfold Trip at all
  have beginAt : go σ (pc+0)=σ:=by
    have z : idx b (pc+0)=σ.pc:=by rw [Nat.add_zero,←atPc];exact Fin.ext (idx_eq σ.pc.isLt)
    unfold go;rw [z]
  rw [beginAt] at all
  have fixed:=fr.join f
  have hold:Fixed σ (go B (pc+17)) S Z:=⟨fixed.keep,fixed.data,fixed.out,fixed.signed,fixed.main,fixed.aux⟩
  refine ⟨_,_,_,all,?_,idx_eq loc.cap,e,hold,tr.keep hold⟩
  · unfold costAt
    dsimp only [d] at *
    omega


#print axioms convert
end WordRAM.Native.Low32.Flat.Trie.Band
