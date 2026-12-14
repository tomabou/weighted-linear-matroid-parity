import StencilSwitch
import PortGraftLedger

/-!
A single caller ABI for *all* sparse-buffer operations. The dynamic
selector in ordinary index register 17 has values 0=read, 1=rank,
2/3=retireRow/Col, 4=reset, 5/6=graftRow/Col. Index 18 is scratch.
A Call is a logical linkage between the actual tape and the next edit
or query in the transcript. It does not supply an instruction answer,
an arithmetic coefficient, a transition cost or a reset decision.
-/
namespace PortStoreABI
open Lean.Grind PortPrefix PortBill PortRankLedger
open PortBufferLedger (Observed)
open StencilRelink (Buffer Frame)
open StencilSwitch (Same)
open StencilCode (Cmd)
open RollCode (Tape)
open RollKernel (Recipe)
open TensorBlocks (Table)
open FiveStore (Store Op)
open StencilEdit (Kind)

def editTag : Kind → Nat
  | .rank => 1
  | .retire false => 2
  | .retire true => 3

def graftTag (col : Bool) := if col then 6 else 5

def branch {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) : Nat → Cmd
  | 0 => StencilRawRead.cmd a.tab
  | 1 => StencilEdit.cmd a .rank
  | 2 => StencilEdit.cmd a (.retire false)
  | 3 => StencilEdit.cmd a (.retire true)
  | 4 => StencilBufferIO.flush a
  | 5 => StencilShearLoop.cmd a.tab false
  | 6 => StencilShearLoop.cmd a.tab true
  | _ => .skip

inductive Call {F P : Type} [Field F] [DecidableEq F] (n D : Nat) (s : Store F)
    (before after : Book F P) (x : Tape F) : Nat → Prop where
  | read (seen : Observed n before after s (x.ix 20) (x.ix 21))
      (hi : x.ix 20<physical n) (hj : x.ix 21<physical n) : Call n D s before after x 0
  | edit {kind : Kind} {o : Op F} (added : Added n before after s o)
      (actual : StencilEdit.Input x (physical n) (FiveBound.width n) kind o) :
      Call n D s before after x (editTag kind)
  | reset (added : Added n before after s .reset) : Call n D s before after x 4
  | graft (col : Bool) {d r : Nat} {H : List Nat}
      (added : Added n before after s (StencilGraft.op F col d r H))
      (args : StencilShearLoop.Args x (physical n) D d r H) :
      Call n D s before after x (graftTag col)

variable {F P : Type} [Field F] [DecidableEq F] {x y z : Tape F}
  {t : Table} {s : Store F} {before after : Book F P} {n D tag k : Nat}

theorem Call.bound (h : Call n D s before after x tag) : tag<7 := by
  cases h with
  | read | reset => decide
  | @edit kind o added actual =>
    cases kind with
    | rank => decide
    | retire col => cases col <;> decide
  | graft col => cases col <;> decide

omit [DecidableEq F] in
theorem transfer (b : Buffer t s (physical n) (FiveBound.width n) D x) (f : Same x y) :
    Buffer t s (physical n) (FiveBound.width n) D y ∧ Frame t (physical n) D x y :=
  StencilShearOne.low b
    ⟨fun _ h => f.fixed _ (by unfold StencilQuiet.Fixed at h;omega)
      (by unfold StencilQuiet.Fixed at h;omega),fun _ _ _ => congrFun f.mem _⟩

omit [Field F] [DecidableEq F] in
theorem editMove {kind : Kind} {o : Op F} {N w : Nat}
    (a : StencilEdit.Input x N w kind o) (f : Same x y) : StencilEdit.Input y N w kind o := by
  cases a with
  | retire col key bound => exact .retire col ((f.fixed _ (by decide) (by decide)).trans key) bound
  | rank args =>
    refine .rank ⟨?_,?_⟩
    · intro i hi
      unfold StencilRankWrite.Outside
      rw [f.fixed 7 (by decide) (by decide),f.fixed 0 (by decide) (by decide),
        f.fixed 3 (by decide) (by decide),f.mem]
      exact args.left i hi
    intro i hi
    unfold StencilRankWrite.Outside
    rw [f.fixed 8 (by decide) (by decide),f.fixed 0 (by decide) (by decide),
      f.fixed 3 (by decide) (by decide),f.mem]
    exact args.right i hi

omit [Field F] [DecidableEq F] in
theorem graftMove {N d r : Nat} {H : List Nat} (lo : 27≤D)
    (a : StencilShearLoop.Args x N D d r H) (f : Same x y) :
    StencilShearLoop.Args y N D d r H := by
  have area := a.area
  have key := f.fixed 25 (by decide) (by decide)
  refine ⟨(f.fixed _ (by decide) (by decide)).trans a.source,
    (f.fixed _ (by decide) (by decide)).trans a.line,a.sourceBound,a.lineBound,by omega,
    by rw [f.fixed _ (by decide) (by decide),key];exact a.stop,a.small,?_⟩
  intro j hj
  rw [key,f.fixed _ (by omega) (by omega)]
  exact a.labels j hj

theorem Call.move (h : Call n D s before after x tag) (lo : 27≤D) (f : Same x y) :
    Call n D s before after y tag := by
  cases h with
  | read seen hi hj =>
    have i := f.fixed 20 (by decide) (by decide)
    have j := f.fixed 21 (by decide) (by decide)
    exact .read (by rw [i,j];exact seen) (by omega) (by omega)
  | edit added actual => exact .edit added (editMove actual f)
  | reset added => exact .reset added
  | graft col added args => exact .graft col added (graftMove lo args f)

def Returned (t : Table) (n D tag : Nat) (after : Book F P) (x y : Tape F) : Prop :=
  ∃ u, FiveStoreBudget.run (FiveBound.width n) (FiveStore.initial after.initial)
      after.log.edits=some (u,after.resets) ∧
    Buffer t u (physical n) (FiveBound.width n) D y ∧ Frame t (physical n) D x y ∧
    (tag=0 → y.mem 1=(after.log.edits.foldl FiveStore.dense after.initial) (x.ix 20) (x.ix 21))

theorem Returned.beforeCall (post : Returned t n D tag after y z) (f : Same x y)
    (g : Frame t (physical n) D x y) : Returned t n D tag after x z := by
  obtain ⟨u,e,p,q,r⟩ := post
  exact ⟨u,e,p,g.trans q,fun h => by rw [r h,f.fixed 20 (by decide) (by decide),
    f.fixed 21 (by decide) (by decide)]⟩

theorem Returned.afterCall (post : Returned t n D tag after x y) (f : Same y z) :
    Returned t n D tag after x z := by
  obtain ⟨u,e,p,q,r⟩ := post
  obtain ⟨l,g⟩ := transfer p f
  exact ⟨u,e,l,q.trans g,fun h => by rw [f.mem,r h]⟩

theorem Returned.dense (post : Returned t n D tag after x y) :
    ∃ u, Buffer t u (physical n) (FiveBound.width n) D y ∧
      FiveStore.eval u=after.log.edits.foldl FiveStore.dense after.initial := by
  obtain ⟨u,e,p,_⟩ := post
  exact ⟨u,p,by simpa only [FiveStore.initial_exact] using FiveStoreBudget.exact_run e⟩

#print axioms Call.bound
#print axioms Call.move
#print axioms Returned.dense
end PortStoreABI
