import WordFieldTrieDive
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


def costAt (N:Nat) := 65*(2*N).log2+43

theorem convert (loc:Lines b pc (route pc) code) (atPc:σ.pc.val=pc) (tr:Tree P N σ)
    (a:Const S.env) (wide:Small b (4*N)) (key:atReg S.env .old k)
    (dim:atReg S.env .terms N) (ok:k<N) (base:index σ 25=P) :
    ∃τ U q,Run C I code ⟨σ,S⟩ (.step ⟨τ,U⟩) q ∧ q≤costAt N ∧ τ.pc.val=pc+17 ∧
      index τ 24=k ∧ Fixed σ τ S U ∧ Tree P N τ := by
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
end WordRAM.Native.Low32.Flat.Trie
