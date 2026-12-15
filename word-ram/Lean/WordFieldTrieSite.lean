import WordFieldTrieRun
import WordFieldTrieBuild
import WordFieldLink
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

theorem indexAt (h : Small b i) (q : Small b (Y.ix i)) :
    index (lower b C (pack x Y j)) i=Y.ix i := by
  change (idx b (Y.ix (idx b i).val)).val=Y.ix i
  rw [idx_eq h,idx_eq q]

theorem ready (h : Full A N N X Y) (lo : 42≤A) (space:Small b (A+2*N)) :
    Native.Low32.Flat.Trie.Tree A N (lower b C (pack x Y j)) := by
  refine ⟨lo,space,?_,?_⟩
  · intro i m
    rw [indexAt (space.down (by omega)) (by rw [h.node _ m];exact space.down (by omega)),h.node _ m]
  intro i m
  rw [indexAt (space.down (by omega)) (by rw [h.leaf _ m];exact space.down (by omega)),h.leaf _ m]

theorem install (sc:Scalars P) (C:Codec F f) (S:File b) (weights:Ix b→Word b)
    (front back:List Code) (ret:Nat) (pre:Start (link front code ret back) u (pack x X front.length) n)
    (lo:42≤A) (dim:X.ix 19=N) (addr:X.ix 25=A) (space:Small b (A+2*N))
    (budget:Small b (n+(12*N+6))) :
    ∃Y t, t≤12*N+7 ∧ Full A N N X Y ∧
      Native.Run C ⟨image b C u,weights⟩ (link front code ret back)
        (state C S (pack x X front.length)) (.step (state C S (pack x Y ret))) t ∧
      Native.Low32.Flat.Trie.Tree A N (lower b C (pack x Y ret)) ∧
      index (lower b C (pack x Y ret)) 25=A ∧ index (lower b C (pack x Y ret)) 24=A+2*N := by
  obtain ⟨Y,ev,h⟩:=build lo dim addr
  obtain ⟨j,l,_,e⟩:=FieldCPU.run sc C S weights front back ret ev pre budget
  have root:Y.ix 25=A:=(h.keep _ (by unfold spare;decide) (by unfold outside;omega)).trans addr
  refine ⟨_,_,by omega,h,e,ready h lo space,?_,?_⟩
  · rw [indexAt (space.down (by omega)) (by rw [root];exact space.down (by omega)),root]
  rw [indexAt (space.down (by omega)) (by rw [h.high];exact space),h.high]

#print axioms install
end WordRAM.FieldCPU.Trie
