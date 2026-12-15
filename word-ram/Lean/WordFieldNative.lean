import WordFieldLink
import StencilEdit
import StencilShearLoop
import StencilBufferIO
import PortBill
namespace WordRAM.FieldCPU
open Ordinary Native ParityCode Lean.Grind ParityRectRun
open Address (price static Bounded)
open RollCode (pack Tape)
set_option maxHeartbeats 2000000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {b f n j k pc : Nat} {sc : Scalars P} {u : Input F P}
  {C : Codec F f} {H : File b} {weights : Ix b→ Word b}
  {x y z : Ctrl F P} {q : List Code} {o : Out b f}
open StencilRelink (Buffer Frame)
open FiveStore (Store Op)
open FiveStoreBudget (tick credit adds forced)
open FiveBill (cells touches)
open RollKernel (Recipe)
open PortBill (physical)
open FiveBound (width)
variable {X Y : Tape F} {N w m D ret : Nat} {S T : FiveStore.Store F} {op : Op F}
  {front back : List Code} {a : Recipe .rect (2*k) (4*k+1)}

def edit (a : Recipe .rect (2*k) (4*k+1)) : Op F → StencilCode.Cmd
  | .rank _ _ => StencilEdit.cmd a .rank
  | .retireCol _ => StencilEdit.cmd a (.retire true)
  | .retireRow _ => StencilEdit.cmd a (.retire false)
  | .row _ _ _ => StencilShearLoop.cmd a.tab false
  | .col _ _ _ => StencilShearLoop.cmd a.tab true
  | .reset => StencilBufferIO.flush a

def quoteEdit (a : Recipe .rect (2*k) (4*k+1)) (N w : Nat) (op : Op F) (j : Nat) :=
  credit op*(StencilEdit.factor a.tab*(N*w)+1) +
  FiveBill.cells op*(StencilShearLoop.factor a.tab*w+1) +
  j*(StencilRepeat.fee a N+256*N^2)

inductive Loaded {F : Type} (X : Tape F) (N w D : Nat) : Op F → Prop where
  | change {o : Op F} {kind : StencilEdit.Kind} (args : StencilEdit.Input X N w kind o) :
      Loaded X N w D o
  | graft (col : Bool) {d r : Nat} {L : List Nat} (args : StencilShearLoop.Args X N D d r L) :
      Loaded X N w D (StencilGraft.op F col d r L)

theorem span (m : Nat) : width m ≤ TensorAVZ.middle .rect (physical m) ∧
    physical m ≤ 64*width m*width m := by
  have h:=FiveBound.width_cover m
  unfold physical
  constructor
  · change width m ≤ width (64*m)
    apply FiveBound.width_iff.mpr
    have := FiveBound.width_cover (64*m)
    omega
  · rw [Nat.mul_assoc,←Nat.pow_two]
    exact Nat.mul_le_mul_left _ h

theorem loaded (buf : Buffer a.tab S (physical m) (width m) D X)
    (arg : Loaded X (physical m) (width m) D op)
    (out : tick (width m) S op=some (T,j)) :
    ∃ Y t, t+1≤quoteEdit a (physical m) (width m) op j ∧ StencilCode.Runs (edit a op) X Y t ∧
      Buffer a.tab T (physical m) (width m) D Y ∧ Frame a.tab (physical m) D X Y := by
  obtain ⟨hu,room⟩:=span m
  cases arg with
  | @change _ kind args =>
    obtain ⟨Y,U,l,h,g,v,e⟩:=StencilEdit.run a hu room buf args
    rw [out] at h
    cases h
    refine ⟨Y,StencilEdit.fee a (physical m) (width m) j,?_,?_,v,e⟩
    · have tiny : FiveBill.cells op=0 := by
        cases args with
        | rank => rfl
        | retire col => cases col <;> rfl
      simp only [quoteEdit,args.credit,tiny,Nat.one_mul,Nat.zero_mul,Nat.add_zero,StencilEdit.fee]
      omega
    · cases args with
      | rank => exact g
      | retire col => cases col <;> exact g
  | graft col args =>
    rename_i d r L
    cases hstep : FiveStore.step S (StencilGraft.op F col d r L) with
    | none => simp [tick,hstep] at out
    | some U =>
      obtain ⟨Y,h,g,v,e⟩:=StencilShearLoop.run (col:=col) buf room args hstep
      rw [out] at h
      cases h
      refine ⟨Y,StencilShearLoop.fee a.tab (width m) L.length,?_,?_,v,e⟩
      · cases col <;> simp [quoteEdit,StencilGraft.op,credit,FiveBill.cells,StencilShearLoop.fee,Nat.mul_add] <;> omega
      · cases col <;> exact g

theorem nativeEdit (sc : Scalars P) (C : Codec F f) (H : File b) (weights : Ix b→Word b)
    (buf : Buffer a.tab S (physical m) (width m) D X)
    (arg : Loaded X (physical m) (width m) D op)
    (out : tick (width m) S op=some (T,j))
    (pre : Start (link front (edit a op) ret back) u (pack x X front.length) n)
    (space : Small b (n+quoteEdit a (physical m) (width m) op j)) :
    ∃ Y t, t≤quoteEdit a (physical m) (width m) op j ∧
      Buffer a.tab T (physical m) (width m) D Y ∧ Frame a.tab (physical m) D X Y ∧
      Native.Run C ⟨image b C u,weights⟩ (link front (edit a op) ret back)
        (state C H (pack x X front.length)) (.step (state C H (pack x Y ret))) t := by
  obtain ⟨Y,t,le,h,v,e⟩:=loaded buf arg out
  obtain ⟨i,g,_,r⟩:=run sc C H weights front back ret h pre (space.down (by omega))
  exact ⟨Y,_,by omega,v,e,r⟩

theorem nativeRead (sc : Scalars P) (C : Codec F f) (H : File b) (weights : Ix b→Word b)
    (buf : Buffer a.tab S (physical m) (width m) D X)
    (hi : X.ix 20<physical m) (hj : X.ix 21<physical m)
    (pre : Start (link front (StencilRawRead.cmd a.tab) ret back) u (pack x X front.length) n)
    (space : Small b (n+StencilRawRead.cost a.tab (width m))) :
    ∃ Y t, t≤StencilRawRead.cost a.tab (width m)+1 ∧
      Buffer a.tab S (physical m) (width m) D Y ∧ Frame a.tab (physical m) D X Y ∧
      Y.mem 1=FiveStore.eval S (X.ix 20) (X.ix 21) ∧
      Native.Run C ⟨image b C u,weights⟩ (link front (StencilRawRead.cmd a.tab) ret back)
        (state C H (pack x X front.length)) (.step (state C H (pack x Y ret))) t := by
  obtain ⟨Y,h,e,v,z⟩:=StencilBufferIO.run buf (span m).2 hi hj
  obtain ⟨i,g,_,r⟩:=run sc C H weights front back ret h pre space
  exact ⟨Y,_,by omega,v,z,e,r⟩

#print axioms nativeEdit
#print axioms nativeRead
end WordRAM.FieldCPU
