import WordFieldTrieSite
import WordFieldTrieLayout
import WordFieldTrieWide
namespace WordRAM.FieldCPU.Trie
open Lean.Grind Native Native.Low32.Flat Ordinary ParityCode StencilCode Probe
open RollCode (Tape pack)
set_option maxHeartbeats 1500000
set_option maxRecDepth 6300
set_option linter.unusedSectionVars false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {b f n A N i j : Nat} {u:Input F P} {X Y:Tape F} {x:Ctrl F P} {C:Codec F f}
  {S:File b} {weights:Ix b→Word b}
  {front back:List Code}


open PortChart (Job)
open StencilPort (header)
open FieldCPU.Gauss (high arena)
open PortController (grand)
variable {D:Job F P} {T:TensorBlocks.Table} {h B:Nat}
  {σ:Ordinary.State b f}

theorem room (big:4≤D.u.m) (hdr:D.header=header T) :
    256≤D.N ∧ 2000*grand D.u+10≤64*D.N ∧
    arena T D+64*D.N+8+800*grand D.u≤rootAt (header T) D.N ∧
    rootAt (header T) D.N=arena T D+96*D.N ∧
    startAt (header T) D.N+3*D.N≤high D := by
  have le:=D.legal.2.1
  have q:256≤D.N:=by unfold Job.N;omega
  have b:32*grand D.u≤D.N:=by
    unfold Job.N grand ParityPriceDigits.count
    unfold Input.n at le ⊢
    omega
  have e:=Nat.mul_le_mul_right D.N q
  have addr:arena T D=header T+8+3*D.N:=rfl
  unfold startAt rootAt high Job.base
  omega

theorem tiny (T:TensorBlocks.Table) : 26<header T:=by unfold header RollRowRoute.fence;omega

structure Open (P B N:Nat) (σ:Ordinary.State b f) : Prop where
  tree:Native.Low32.Flat.Trie.Tree P (64*N) σ
  beginAt:index σ 25=P
  secure:P+2*(64*N)≤B
  limit:Small b (B+66*N)
  wide:Small b (4*(64*N))
  dim:index σ 19=N
  left:index σ 6=B
  middle:index σ 21=B+N
  right:index σ 7=B+2*N

theorem provided (board:Board h N X Y) (lo:26<h) (big:0<N)
    (space:Small b (startAt h N+66*N)) :
    Open (rootAt h N) (startAt h N) N (lower b C (pack x Y j)) := by
  have high:42≤rootAt h N:=by unfold rootAt;omega
  have offset:startAt h N=rootAt h N+128*N:=rfl
  refine ⟨⟨high,space.down (by omega),?_,?_⟩,?_,by omega,space,
    space.down (by unfold startAt rootAt;omega),?_,?_,?_,?_⟩
  · intro i m
    rw [indexAt (space.down (by omega)) (by rw [board.node _ m];exact space.down (by omega)),board.node _ m]
  · intro i m
    rw [indexAt (space.down (by omega)) (by rw [board.leaf _ m];exact space.down (by omega)),board.leaf _ m]
  · rw [indexAt (space.down (by omega)) (by rw [board.root];exact space.down (by omega)),board.root]
  · rw [indexAt (space.down (by omega)) (by rw [board.dim];exact space.down (by omega)),board.dim]
  · rw [indexAt (space.down (by omega)) (by rw [board.left];exact space.down (by omega)),board.left]
  · rw [indexAt (space.down (by omega)) (by rw [board.middle];exact space.down (by omega)),board.middle]
  rw [indexAt (space.down (by omega)) (by rw [board.right];exact space.down (by omega)),board.right]

theorem launch (sc:Scalars P) (C:Codec F f) (S:File b) (weights:Ix b→Word b)
    (front back:List Code) (ret:Nat) (pre:Start (link front (project (header T)) ret back) D.u (pack x X front.length) n)
    (big:4≤D.u.m) (hdr:D.header=header T) (dim:X.ix (header T)=D.N)
    (endAt:high D≤X.ix (header T+1)) (budget:Small b (n+(1428*D.N+343))) :
    ∃Y t, t≤1428*D.N+344 ∧ Board (header T) D.N X Y ∧
      Native.Run C ⟨image b C D.u,weights⟩ (link front (project (header T)) ret back)
        (state C S (pack x X front.length)) (.step (state C S (pack x Y ret))) t ∧
      Open (rootAt (header T) D.N) (startAt (header T) D.N) D.N (lower b C (pack x Y ret)) := by
  have a:=room big hdr
  have top:X.ix (header T+1)≤n:=pre.moves.2 _
  have fit:Small b (startAt (header T) D.N+66*D.N):=budget.down (by omega)
  obtain ⟨Y,ev,h⟩:=layout (tiny T) (by omega) dim
  obtain ⟨j,l,_,e⟩:=FieldCPU.run sc C S weights front back ret ev pre budget
  exact ⟨_,_,by omega,h,e,provided h (tiny T) (by omega) fit⟩

#print axioms launch
end WordRAM.FieldCPU.Trie
