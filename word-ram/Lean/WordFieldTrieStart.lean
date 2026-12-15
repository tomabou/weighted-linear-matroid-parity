import WordFieldTrieCode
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


structure Fixed (σ τ:State b f) (S U:File b) : Prop where
  keep : ∀j,Small b j→j≠24→index τ j=index σ j
  data : τ.data=σ.data
  out : τ.out=σ.out
  signed : ∀j,j≠.outer→j≠.inner→U.env j=S.env j
  main : U.main=S.main
  aux : U.aux=S.aux

theorem Fixed.join (a:Fixed σ τ S U) (b:Fixed τ υ U V) : Fixed σ υ S V :=
  ⟨fun j l e=>(b.keep j l e).trans (a.keep j l e),b.data.trans a.data,b.out.trans a.out,
    fun j l e=>(b.signed j l e).trans (a.signed j l e),b.main.trans a.main,b.aux.trans a.aux⟩

theorem Fixed.cpu (fit:Small b 24) (σ:State b f) (S:File b) (k:Nat) :
    Fixed σ (set σ 24 k) S S :=
  ⟨fun _ l e=>set_index l fit e,rfl,rfl,fun _ _ _=>rfl,rfl,rfl⟩

theorem Fixed.env (σ:State b f) (S:File b) (z:Int) (reg:Reg) (ok:reg=.outer∨reg=.inner) :
    Fixed σ σ S (setReg S reg z) := by
  refine ⟨fun _ _ _=>rfl,rfl,rfl,?_,rfl,rfl⟩
  intro j l e
  rcases ok with rfl|rfl <;>simp only [setReg,bind,ite_eq_right l,ite_eq_right e]

structure Scale (ρ : Env b) (n i:Nat) : Prop extends Const ρ where
  target : atReg ρ .outer n
  unit : atReg ρ .inner i

theorem double (s:Scale ρ n i) (room:Small b (2*n)) (le:i≤n) :
    Eval h ρ twice (2*i:Nat) 3 ∧ Eval h ρ middle ((2*i:Nat)+( -1:Int)*n) 7 := by
  have size:=room.down (show 2*i≤2*n by omega)
  have d : Eval h ρ twice (2*i:Nat) 3 := by
    rw [show ((2*i:Nat):Int)=(i:Int)+i by omega]
    exact .add (var_read s.unit) (var_read s.unit) (by unfold Fits;unfold Small at size;omega)
  exact ⟨d,.add d (.mul (var_read s.neg) (var_read s.target) (by unfold Fits;unfold Small at room;omega))
    (by unfold Fits;unfold Small at room;omega)⟩

theorem lead (loc:Lines b pc (route pc) code) (s:Scale S.env n i)
    (room:Small b (2*n)) (lo:i*2^d≤n) (hi:n<2*(i*2^d)) :
    ∃U,Trip C I code pc 2 6 σ σ S U (23*d+18) ∧ Scale U.env n (i*2^d) ∧ Fixed σ σ S U := by
  induction d generalizing S i with
  | zero=>
    simp only [Nat.pow_zero,Nat.mul_one] at lo hi ⊢
    have a:Trip C I code pc 2 3 σ σ S S 12:=
      pass loc (c:=4) ⟨by decide,rfl⟩ (double s room lo).2 (by omega)
    have e:Trip C I code pc 3 6 σ σ S S 6:=take loc ⟨by decide,rfl⟩ Eval.zero (by decide)
    exact ⟨_,a.join e,s,fun _ _ _=>rfl,rfl,rfl,fun _ _ _=>rfl,rfl,rfl⟩
  | succ d ih=>
    rw [show i*2^(d+1)=2*i*2^d by rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_comm _ 2,Nat.mul_assoc]] at lo hi ⊢
    have le:=Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos d)) lo
    obtain ⟨tw,ck⟩:=double (h:=S.main) s room (by omega)
    have a:Trip C I code pc 2 4 σ σ S S 12:=take loc ⟨by decide,rfl⟩ ck (by omega)
    let Y:=setReg S .inner (2*i:Nat)
    have g:Trip C I code pc 4 5 σ σ S Y 5:=putAt loc ⟨by decide,rfl⟩ tw
    have h:Trip C I code pc 5 2 σ σ Y Y 6:=take loc ⟨by decide,rfl⟩ Eval.zero (by decide)
    have y:Scale Y.env n (2*i):=⟨⟨s.one,s.neg,s.space⟩,s.target,one_bound (room.down (by omega))⟩
    obtain ⟨U,run,v,r⟩:=ih y lo hi
    rw [show 23*(d+1)+18=12+5+6+(23*d+18) by omega]
    exact ⟨_,((a.join g).join h).join run,v,(Fixed.env _ _ _ _ (.inr rfl)).join r⟩

theorem gapNat (c:Const ρ) {j₀ k₀:Reg} (x:atReg ρ j₀ i) (y:atReg ρ k₀ j) (hij:j≤i) :
    Eval h ρ (gap j₀ k₀) (i-j:Nat) 5 := by
  rw [show ((i-j:Nat):Int)=(i:Int)+ -1*j by omega]
  exact test c x y

theorem start (loc:Lines b pc (route pc) code) (a:Const S.env) (wide:Small b (4*N))
    (key:atReg S.env .old k) (dim:atReg S.env .terms N) (ok:k<N) (base:index σ 25=P) (room:Small b (P+2*N)) :
    let d:=(N+k).log2
    ∃τ U,Trip C I code pc 0 8 σ τ S U (23*d+32) ∧ Scale U.env (N+k-2^d) (2^d) ∧
      index τ 24=P+1 ∧ Fixed σ τ S U := by
  let d:=(N+k).log2
  have low : 2^d≤N+k:=Nat.log2_self_le (by omega)
  have high : N+k<2^(d+1):=(Nat.log2_lt (by omega)).mp (by change d<d+1;omega)
  have add : Eval S.main S.env (.add (.reg .terms) (.reg .old)) (N+k:Nat) 3:=by
    rw [Int.natCast_add]
    exact .add (var_read dim) (var_read key) (by rw [←Int.natCast_add];exact nat_fits (wide.down (by omega)))
  let Y:=setReg S .outer (N+k:Nat)
  let Z:=setReg Y .inner 1
  have r:Trip C I code pc 0 1 σ σ S Y 5:=putAt loc ⟨by decide,rfl⟩ add
  have v:Trip C I code pc 1 2 σ σ Y Z 1:=literal loc ⟨by decide,rfl⟩ (nat_fits (a.space.down (show 1≤66 by decide)))
  have u0:atReg Y.env .outer (N+k:Nat):=one_bound (wide.down (by omega))
  have z:Scale Z.env (N+k) 1:=⟨⟨a.one,a.neg,a.space⟩,u0,one_bound (a.space.down (by decide))⟩
  obtain ⟨U,run,w,f⟩:=lead (C:=C) (I:=I) (σ:=σ) (d:=d) loc z (wide.down (by omega))
    (by rw [Nat.one_mul];exact low) (by rw [Nat.one_mul,Nat.mul_comm];exact high)
  rw [Nat.one_mul] at w
  let V:=setReg U .outer (N+k-2^d:Nat)
  have e:Trip C I code pc 6 7 σ σ U V 7:=putAt loc ⟨by decide,rfl⟩ (gapNat w.toConst w.target w.unit low)
  have q:Trip C I code pc 7 8 σ (set σ 24 (index σ 25+1)) V V 1:=advanceAt loc ⟨by decide,rfl⟩
  have fr:Fixed σ σ S Z:=(Fixed.env _ _ _ _ (.inl rfl)).join (Fixed.env _ _ _ _ (.inr rfl))
  dsimp only
  rw [show 23*(N+k).log2+32=5+1+(23*d+18)+7+1 by change 23*d+32=_;omega]
  refine ⟨_,_,(((r.join v).join run).join e).join q,
    ⟨⟨w.one,w.neg,w.space⟩,one_bound (wide.down (by omega)),w.unit⟩,?_,
    (((fr.join f).join (Fixed.env _ _ _ _ (.inl rfl))).join (Fixed.cpu (a.space.down (by decide)) _ _ _))⟩
  rw [base,set_ok (room.down (by omega))]

#print axioms start
end WordRAM.Native.Low32.Flat.Trie
