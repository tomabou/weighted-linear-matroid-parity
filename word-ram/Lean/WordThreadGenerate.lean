import WordThreadDFS

/-! No supplied tree structure or hit candidates. Only a contiguous stream of sorted sender pairs is read. -/
namespace WordRAM.Native.Consult.Build
open Ordinary ParityCode Lean.Grind FieldCPU Threaded Mixed
open WordFredman StencilCode
open RollCode (Tape setI)
open ParityMachine (put)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6200
variable {F : Type} [Field F] [DecidableEq F]
    {X Y Z W : Tape F} {b f m n d off source limit p q s a l r t g k v base : Nat}
    {xs ys : List Cell} {ρ : State b f}


def init := [Atom.mov 7 8,.set 13 28,.set 19 0,.set 20 1]
def seedCode := block init ;;ₜ block (emit [11,12,13,19])
def whole := seedCode ;;ₜ cmd

structure Layout (X : Tape F) (n : Nat) : Prop where
  lo : 29≤X.ix 8
  room : X.ix 8+4+13*n≤X.ix 10
  source : X.ix 10+n<X.ix 11
  endAt : X.ix 12=X.ix 11+2*n

structure Seed (X Y : Tape F) (n : Nat) : Prop where
  keep : ∀i, quiet i → (i<X.ix 8 ∨ X.ix 8+4≤i) → Y.ix i=X.ix i
  mem : Y.mem=X.mem
  free : Y.ix 8=X.ix 8+4
  leaf : Y.ix 10=X.ix 10
  ready : Ready Y (X.ix 11) n 28 0

theorem seed (sp : Layout X n) : ∃Y, Runs seedCode X Y 12 ∧ Seed X Y n := by
  let A := after X init
  have first : Runs (block init) X A 4 := straight _ _
  have lo := sp.lo
  have room := sp.room
  have src := sp.source
  have free : A.ix 8=X.ix 8 := rfl
  obtain ⟨Y,r,e⟩ := group (src:=[11,12,13,19]) (X:=A) (by omega) (by simp)
  have fixed (j : Nat) (ne : j≠8) (gap : j<27) : Y.ix j=A.ix j :=
    e.keep _ ne (.inl (by omega))
  have leaf : Y.ix 10=X.ix 10 := fixed _ (by decide) (by decide)
  have next : Y.ix 8=X.ix 8+4 := e.free
  have start : Y.ix 7=X.ix 8 := fixed _ (by decide) (by decide)
  refine ⟨Y,first.seq r,?_,e.mem,next,leaf,?_,by omega,by decide,by omega,by omega,by omega,
    fixed 19 (by decide) (by decide),fixed 20 (by decide) (by decide)⟩
  · intro i q space
    unfold quiet at q
    rw [e.keep _ (by omega) (by exact space)]
    simp [A,init,after,act,setI,ParityMachine.put] <;> grind
  rw [start]
  exact ⟨e.data 0 11 rfl,(e.data 1 12 rfl).trans sp.endAt,e.data 2 13 rfl,e.data 3 19 rfl⟩

structure Result (X Y : Tape F) (b f d m : Nat) (xs : List Cell) : Prop where
  keep : ∀i, quiet i → i≠28 → (i<X.ix 8 ∨ X.ix 10+xs.length<i) → Y.ix i=X.ix i
  mem : Y.mem=X.mem
  tree : LoadedTree Y b f (X.ix 10) m (grow d 0 xs)

theorem generate (sp : Layout X xs.length) (fit : xs.length<2^d)
    (cap : Small b (X.ix 10+xs.length)) (data : Values X (X.ix 11) m xs) :
    ∃Y, Runs whole X Y (13+fee d xs.length) ∧ Result X Y b f d m xs := by
  obtain ⟨A,k,sd⟩ := seed sp
  have ⟨lo,room,src,_⟩ := sp
  have := sd.free
  have := sd.leaf
  have read : Values A (X.ix 11) m xs := by
    intro i z e
    rw [sd.keep _ (by unfold quiet;omega) (by omega),sd.keep _ (by unfold quiet;omega) (by omega)]
    exact data _ _ e
  obtain ⟨Y,r,out⟩ := traverse (b:=b) (f:=f) (off:=0) (base:=X.ix 10)
    fit sd.ready sd.leaf (by rw [sd.leaf];exact cap) read
  have stop : Runs cmd Y Y 1 := ⟨_,.stop (by rw [out.zero,out.top];omega),Nat.le_refl _⟩
  refine ⟨Y,(k.seq (r _ _ stop)).mono (by omega),?_,out.mem.trans sd.mem,?_⟩
  · intro i q ne far
    exact (out.keep _ q ne (by unfold Own;omega)).trans (sd.keep _ q (by omega))
  intro ρ high
  apply out.tree
  intro i active
  unfold Own at active
  exact high i (by omega) (cap.down (by omega))

open StencilRelink (Buffer)
open RollCode (pack)
variable {P : Type} [IntModule P] [LE P] [DecidableLE P]
  {inp : Input F P} {x : Ctrl F P} {N widthN D ret : Nat} {S : FiveStore.Store F}
  {C : Codec F f} {H : File b} {weights : Ix b → Word b}
  {U : TensorBlocks.Table} {front back : List Code}

theorem Result.buffer (a : Result X Y b f d m xs) (sp : Layout X xs.length)
    (buf : Buffer U S N widthN D X) (low : D+N*9≤X.ix 8)
    (high : X.ix 10+xs.length<X.ix (StencilPort.header U+1)) :
    Buffer U S N widthN D Y := by
  have := sp.lo
  have := sp.room
  refine Arena.preserve buf (fun i pin=>a.keep i ?_ ?_ ?_) a.mem
  · unfold quiet;unfold Arena.pinned StencilPort.header RollRowRoute.fence RollRowRoute.bank at pin
    unfold StencilPort.header RollRowRoute.fence RollRowRoute.bank at high;omega
  · unfold Arena.pinned StencilPort.header RollRowRoute.fence RollRowRoute.bank at pin
    unfold StencilPort.header RollRowRoute.fence RollRowRoute.bank at high;omega
  unfold Arena.pinned at pin;omega

theorem native (sc : Scalars P) (sp : Layout X xs.length) (fit : xs.length<2^d)
    (data : Values X (X.ix 11) m xs)
    (buf : Buffer U S N widthN D X) (low : D+N*9≤X.ix 8)
    (high : X.ix 10+xs.length<X.ix (StencilPort.header U+1))
    (pre : Start (FieldCPU.link front whole ret back) inp (pack x X front.length) n)
    (room : Small b (n+(13+fee d xs.length))) :
    ∃ Y j, j≤13+fee d xs.length ∧ Result X Y b f d m xs ∧ Buffer U S N widthN D Y ∧
      Start (FieldCPU.link front whole ret back) inp (pack x Y (front.length+StencilCode.size whole)) (n+j) ∧
      Run C (env C inp weights) (FieldCPU.link front whole ret back)
        (FieldCPU.state C H (pack x X front.length)) (.step (FieldCPU.state C H (pack x Y ret))) (j+1) := by
  have cap : Small b (X.ix 10+xs.length) :=
    room.down (Nat.le_trans (Nat.le_of_lt high) (Nat.le_trans
      (pre.moves.2 _) (Nat.le_add_right _ _)))
  obtain ⟨Y,r,out⟩ := generate (f:=f) sp fit cap data
  obtain ⟨j,le,start,run⟩ := FieldCPU.run sc C H weights front back ret r pre room
  exact ⟨Y,j,le,out,out.buffer sp buf low high,start,run⟩

#print axioms native
end WordRAM.Native.Consult.Build
