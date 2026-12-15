import WordFieldCommands
/-! Port driver that never accepts preloaded rank coefficients.
The host supplies logical masks, indices and tape layout, not computed
vectors. Each rank follows a genuine live nonzero pivot and runs a
physical factor preparation block in this same native program. -/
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

open ForestLine.Executable
open WordField (Model)
open WordField.Gate (blockCmd)
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]

inductive Driver (a : Recipe .rect (2*k) (4*k+1)) (C : Codec F f) (u : Input F P)
    (weights : Ix b→Word b) (q : List Code) (post : Machine b f→Prop) :
    FiveStore.Store F → List (Op F) → Nat → Machine b f → Nat → Nat → Prop where
  | done {S : FiveStore.Store F} {s t : Machine b f} {h : Nat}
      (out : Native.Run C (env C u weights) q s (.step t) h) (ok : post t) :
      Driver a C u weights q post S [] 0 s 0 h
  | host {S : FiveStore.Store F} {es : List (Op F)} {j h r i : Nat} {s t : Machine b f}
      (part : Native.Run C (env C u weights) q s (.step t) i)
      (next : Driver a C u weights q post S es j t r h) :
      Driver a C u weights q post S es j s r (i+h)
  | consult {S : FiveStore.Store F} {es : List (Op F)} {h pc ret D n r j : Nat}
      {x : Ctrl F P} {H : File b} {X : Tape F}
      (site : Site q (StencilRawRead.cmd a.tab) pc ret)
      (buf : Buffer a.tab S (physical u.n) (width u.n) D X)
      (hi : X.ix 20<physical u.n) (hj : X.ix 21<physical u.n)
      (pre : Start q u (pack x X pc) n)
      (space : Small b (n+StencilRawRead.cost a.tab (width u.n)))
      (next : ∀ Y, Buffer a.tab S (physical u.n) (width u.n) D Y →
        Frame a.tab (physical u.n) D X Y → Y.mem 1=FiveStore.eval S (X.ix 20) (X.ix 21) →
        Driver a C u weights q post S es j (state C H (pack x Y ret)) r h) :
      Driver a C u weights q post S es j (state C H (pack x X pc)) (r+1) h
  | apply {S T : FiveStore.Store F} {op : Op F} {es : List (Op F)} {h pc ret D n r i j : Nat}
      {x : Ctrl F P} {H : File b} {X : Tape F}
      (site : Site q (edit a op) pc ret)
      (buf : Buffer a.tab S (physical u.n) (width u.n) D X)
      (cheap : ∀ l r, op ≠ Op.rank l r)
      (arg : Loaded X (physical u.n) (width u.n) D op)
      (out : tick (width u.n) S op=some (T,i))
      (pre : Start q u (pack x X pc) n)
      (space : Small b (n+quoteEdit a (physical u.n) (width u.n) op i))
      (next : ∀ Y, Buffer a.tab T (physical u.n) (width u.n) D Y →
        Frame a.tab (physical u.n) D X Y →
        Driver a C u weights q post T es j (state C H (pack x Y ret)) r h) :
      Driver a C u weights q post S (op::es) (i+j) (state C H (pack x X pc)) r h

  | form {S T : FiveStore.Store F} {es : List (Op F)} {h pc pc' ret D n reads i j : Nat}
      {x : Ctrl F P} {H : File b} {X : Tape F}
      {s z : Frontline F P} {top high : Nat} {name stage : Nat→Nat} {J : WordField.Gate.Spec}
    (site : Site q (blockCmd a.tab J.rev J.border) pc pc')
    (rank : Site q (edit a (J.op s z stage)) pc' ret)
    (v : s.desk.shelf.Sparse) (model : Model s name top S)
    (agree : WordField.Agree s z name stage top high) (ok : WordField.Gate.Safe s z J)
    (ready : WordField.Gate.Selected J z stage (physical u.n) X)
    (buf : Buffer a.tab S (physical u.n) (width u.n) D X) (small : high≤physical u.n)
    (hd : X.ix 22=name J.row) (hr : X.ix 23=name J.col)
    (pre : Start q u (pack x X pc) n) (smallPC : pc'≤n)
    (out : tick (width u.n) S (J.op s z stage)=some (T,i))
    (space : Small b (n+prep a u.n+
      quoteEdit a (physical u.n) (width u.n) (J.op s z stage) i))
    (next : ∀ Y, Buffer a.tab T (physical u.n) (width u.n) D Y →
      Frame a.tab (physical u.n) D X Y →
      Driver a C u weights q post T es j (state C H (pack x Y ret)) reads h) :
    Driver a C u weights q post S (J.op s z stage::es) (i+j)
      (state C H (pack x X pc)) reads h
  | pad {S : FiveStore.Store F} {es : List (Op F)} {j h r H R : Nat} {s : Machine b f}
      (e : r≤R) (c : h≤H) (run : Driver a C u weights q post S es j s r h) :
      Driver a C u weights q post S es j s R H

variable {s : Machine b f} {post : Machine b f→Prop} {es : List (Op F)} {r h : Nat}
theorem Driver.run (sc : Scalars P) (trace : Driver a C u weights q post S es j s r h) :
    ∃ t p, Native.Run C (env C u weights) q s (.step t) p ∧ post t ∧
      p≤h+receipt a u.n es j r+adds es*prep a u.n := by
  induction trace with
  | done out ok => exact ⟨_,_,out,ok,by omega⟩
  | host part _ ih =>
    obtain ⟨t,p,run,ok,le⟩:=ih
    exact ⟨t,_,part.append run,ok,by omega⟩
  | @consult S es h pc ret D n r j x H X site buf hi hj pre space _ ih =>
    obtain ⟨front,back,rfl,rfl⟩:=site
    obtain ⟨Y,p,le,v,fm,e,run⟩:=nativeRead sc C H weights buf hi hj pre space
    obtain ⟨t,_,g,ok,cost⟩:=ih Y v fm e
    refine ⟨t,_,run.append g,ok,?_⟩
    unfold receipt at cost ⊢
    rw [Nat.succ_mul r];omega
  | @apply S T o es h pc ret D n r i j x H X site buf _ arg out pre space _ ih =>
    obtain ⟨front,back,rfl,rfl⟩:=site
    obtain ⟨Y,p,le,v,fm,run⟩:=nativeEdit sc C H weights buf arg out pre space
    obtain ⟨t,_,g,ok,cost⟩:=ih Y v fm
    refine ⟨t,_,run.append g,ok,?_⟩
    rw [receipt_cons]
    have inc : adds es≤adds (o::es) := by
      simp only [adds,List.map_cons,List.sum_cons];omega
    have :=Nat.mul_le_mul_right (prep a u.n) inc
    omega
  | @form S T es h pc pc' ret D n r i j x H X s z top high name stage J site rank v model agree ok ready buf small hd hr pre smallPC out space _ ih =>
    obtain ⟨Y,t,le,g,addr,bf,fm,ld⟩:=formRun sc C H weights site v model agree ok ready buf small
      hd hr pre smallPC (space.down (Nat.le_add_right _ _))
    obtain ⟨front,back,rfl,rfl⟩:=rank
    obtain ⟨Z,p,lim,bZ,fr,ed⟩:=nativeEdit sc C H weights bf ld out addr
      (space.down (Nat.add_le_add_right (Nat.add_le_add_left le n) _))
    obtain ⟨u',_,endRun,done,cost⟩:=ih Z bZ (fm.trans fr)
    refine ⟨u',_,g.append (ed.append endRun),done,?_⟩
    rw [receipt_cons]
    have rise : adds (J.op s z stage::es) = 1+adds es := rfl
    rw [rise,Nat.add_mul 1,Nat.one_mul]
    omega
  | pad e c _ ih =>
    obtain ⟨t,p,run,ok,le⟩:=ih
    refine ⟨t,p,run,ok,?_⟩
    unfold receipt at *
    have :=Nat.mul_le_mul_right (StencilRawRead.cost a.tab (width u.n)+1) e
    omega

#print axioms Driver.run
end WordRAM.FieldCPU
