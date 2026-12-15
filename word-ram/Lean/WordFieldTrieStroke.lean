import WordFieldTrieColumn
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


variable {w:Lane} {J B src:Nat} {v:Nat→Nat} {xs ys:List Code}

theorem leftPart (L:Lines b pc (xs++ys) code) : Lines b pc xs code := by
  have fit:=L.cap
  rw [List.length_append] at fit
  refine ⟨fit.down (by omega),?_⟩
  intro j m
  rw [L.line _ (by rw [List.length_append];omega),List.getD,List.getD,List.getElem?_append_left m]

theorem rightPart (L:Lines b pc (xs++ys) code) : Lines b (pc+xs.length) ys code := by
  have fit:=L.cap
  rw [List.length_append] at fit
  refine ⟨fit.down (by omega),?_⟩
  intro j m
  rw [Nat.add_assoc,L.line _ (by rw [List.length_append];omega),List.getD,List.getD,
    List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]

def stroke (w:Lane) (src pc:Nat) :=
  [.ordinary (.mov (.reg 23) (.reg src))] ++ chute w (pc+1) ++ [.ordinary (.mov (.reg 5) (.reg 23))]

structure Screen (B n:Nat) (σ τ:State b f) (S U:File b) : Prop where
  keep : ∀j,Small b j→j≠5→j≠23→j≠24→(j<B ∨ B+n≤j)→index τ j=index σ j
  data : τ.data=σ.data
  out : τ.out=σ.out
  signed : ∀j,j≠.ti→j≠.old→j≠.outer→j≠.inner→U.env j=S.env j
  main : U.main=S.main
  aux : U.aux=S.aux

structure Cabin (P B N:Nat) (σ:State b f) (S:File b) : Prop where
  tree:Tree P N σ
  beginAt:index σ 25=P
  secure:P+2*N≤B
  limit:Small b (B+3*N)
  wide:Small b (4*N)
  dim:atReg S.env .terms N
  one:Const S.env
  left:index σ 6=B
  middle:index σ 21=B+N
  right:index σ 7=B+2*N

theorem Cabin.keep (c:Cabin P B N σ S) (h:Screen j n σ τ S U) (lo:B≤j) :
    Cabin P B N τ U := by
  have q:=c.tree.low
  have y:=c.secure
  have safe (i:Nat) (sm:Small b i) (l:i<P+2*N) (ok:i≤4 ∨ (5<i∧i≤22) ∨ 24<i) :
      index τ i=index σ i:=h.keep _ sm (by omega) (by omega) (by omega) (by omega)
  refine ⟨⟨q,c.tree.room,?_,?_⟩,(safe _ (c.one.space.down (by decide)) (by omega) (by decide)).trans c.beginAt,
    c.secure,c.limit,c.wide,?_,⟨?_,?_,c.one.space⟩,
    (safe _ (c.one.space.down (by decide)) (by omega) (by decide)).trans c.left,
    (safe _ (c.one.space.down (by decide)) (by omega) (by decide)).trans c.middle,
    (safe _ (c.one.space.down (by decide)) (by omega) (by decide)).trans c.right⟩
  · intro i m;rw [safe _ (c.tree.room.down (by omega)) (by omega) (by omega),c.tree.node _ m]
  · intro i m;rw [safe _ (c.tree.room.down (by omega)) (by omega) (by omega),c.tree.leaf _ m]
  all_goals unfold atReg;rw [h.signed _ (by decide) (by decide) (by decide) (by decide)]
  · exact c.dim
  · exact c.one.one
  exact c.one.neg

theorem paint (L:Lines b pc (stroke w src pc) code) (atPc:σ.pc.val=pc)
    (c:Cabin P B N σ S) (row:Column S.main w N n v J)
    (ini:index σ src=j) (lo:B≤j) (hi:j≤B+2*N) :
    ∃τ U q,Run C I code ⟨σ,S⟩ (.step ⟨τ,U⟩) q ∧ q≤charge J N n+2 ∧ τ.pc.val=pc+26 ∧
      Screen j n σ τ S U ∧ Cabin P B N τ U ∧ index τ 5=j+n ∧ ∀r<n,index τ (j+r)=v r := by
  have fit:Small b (pc+26):=L.cap
  let A:=set σ 23 (index σ src)
  have a:Tick C I code ⟨σ,S⟩ (.step ⟨A,S⟩) 1:=
    L.issue (i:=0) (op:=.mov (.reg 23) (.reg src)) (show 0<26 by decide) atPc rfl rfl
  have l:Lines b (pc+1) (chute w (pc+1)) code:=rightPart (leftPart L)
  have hold (i:Nat) (si:Small b i) (ne:i≠23) : index A i=index σ i :=
    set_index si (c.one.space.down (by decide)) ne
  have low:=c.tree.low
  have gap:=c.secure
  have head:Head P j N A S:=by
    refine ⟨⟨low,c.tree.room,?_,?_⟩,(hold _ (c.one.space.down (by decide)) (by decide)).trans c.beginAt,
      by omega,c.limit.down (by omega),c.wide,?_,c.dim,c.one⟩
    · intro i m;rw [hold _ (c.tree.room.down (by omega)) (by omega),c.tree.node _ m]
    · intro i m;rw [hold _ (c.tree.room.down (by omega)) (by omega),c.tree.leaf _ m]
    unfold A;rw [ini,set_ok (c.limit.down (by omega))]
  obtain ⟨Z,U,q,r,le,p,h,z,v⟩:=writeColumn (C:=C) (I:=I) l
    (setpc atPc (fit.down (by omega))) head row
  let Y:=set Z 5 (index Z 23)
  have step:Tick C I code ⟨Z,U⟩ (.step ⟨Y,U⟩) 1:=
    L.issue (i:=25) (op:=.mov (.reg 5) (.reg 23)) (show 25<26 by decide) p rfl rfl
  have eq (i:Nat) (si:Small b i) (ne:i≠5) : index Y i=index Z i :=
    set_index si (c.one.space.down (by decide)) ne
  have fr:Screen j n σ Y S U:=⟨fun i m e f g o=>(eq _ m e).trans
    ((h.keep _ m f g o).trans (hold _ m f)),h.data,h.out,h.signed,h.main,h.aux⟩
  have size:=row.size
  refine ⟨_,_,_,(Run.more a r).append (.one step),by omega,setpc p fit,fr,c.keep fr lo,?_,?_⟩
  · unfold Y;rw [z.cur,set_ok (c.limit.down (by omega))]
  intro i m
  rw [eq _ (c.limit.down (by omega)) (by omega),v _ m]

#print axioms paint
end WordRAM.Native.Low32.Flat.Trie
