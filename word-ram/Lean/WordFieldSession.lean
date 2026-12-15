import WordFieldTariff
import WordCPUUnique
/-! Interleaved port calls of one fixed Native program. A caller supplies
actual code for dispatch and operand preparation. Continuation obligations
are for every valid post-buffer, not a guessed oracle reply or a supplied
execution of the expensive kernel. -/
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

def Site (q : List Code) (c : StencilCode.Cmd) (pc ret : Nat) :=
  ∃ front back, q=link front c ret back ∧ pc=front.length

abbrev env (C : Codec F f) (u : Input F P) (weights : Ix b→Word b) : InputROM b f :=
  ⟨image b C u,weights⟩

inductive Session (a : Recipe .rect (2*k) (4*k+1)) (C : Codec F f) (u : Input F P)
    (weights : Ix b→Word b) (q : List Code) (post : Machine b f→Prop) :
    FiveStore.Store F → List (Op F) → Nat → Machine b f → Nat → Nat → Prop where
  | done {S : FiveStore.Store F} {s t : Machine b f} {h : Nat}
      (out : Native.Run C (env C u weights) q s (.step t) h) (ok : post t) :
      Session a C u weights q post S [] 0 s 0 h
  | host {S : FiveStore.Store F} {es : List (Op F)} {j h r i : Nat} {s t : Machine b f}
      (part : Native.Run C (env C u weights) q s (.step t) i)
      (next : Session a C u weights q post S es j t r h) :
      Session a C u weights q post S es j s r (i+h)
  | consult {S : FiveStore.Store F} {es : List (Op F)} {h pc ret D n r j : Nat}
      {x : Ctrl F P} {H : File b} {X : Tape F}
      (site : Site q (StencilRawRead.cmd a.tab) pc ret)
      (buf : Buffer a.tab S (physical u.n) (width u.n) D X)
      (hi : X.ix 20<physical u.n) (hj : X.ix 21<physical u.n)
      (pre : Start q u (pack x X pc) n)
      (space : Small b (n+StencilRawRead.cost a.tab (width u.n)))
      (next : ∀ Y, Buffer a.tab S (physical u.n) (width u.n) D Y →
        Frame a.tab (physical u.n) D X Y → Y.mem 1=FiveStore.eval S (X.ix 20) (X.ix 21) →
        Session a C u weights q post S es j (state C H (pack x Y ret)) r h) :
      Session a C u weights q post S es j (state C H (pack x X pc)) (r+1) h
  | apply {S T : FiveStore.Store F} {op : Op F} {es : List (Op F)} {h pc ret D n r i j : Nat}
      {x : Ctrl F P} {H : File b} {X : Tape F}
      (site : Site q (edit a op) pc ret)
      (buf : Buffer a.tab S (physical u.n) (width u.n) D X)
      (arg : Loaded X (physical u.n) (width u.n) D op)
      (out : tick (width u.n) S op=some (T,i))
      (pre : Start q u (pack x X pc) n)
      (space : Small b (n+quoteEdit a (physical u.n) (width u.n) op i))
      (next : ∀ Y, Buffer a.tab T (physical u.n) (width u.n) D Y →
        Frame a.tab (physical u.n) D X Y →
        Session a C u weights q post T es j (state C H (pack x Y ret)) r h) :
      Session a C u weights q post S (op::es) (i+j) (state C H (pack x X pc)) r h

variable {s : Machine b f} {post : Machine b f→Prop} {es : List (Op F)} {r h : Nat}
theorem Session.run (sc : Scalars P) (trace : Session a C u weights q post S es j s r h) :
    ∃ t p, Native.Run C (env C u weights) q s (.step t) p ∧ post t ∧
      p≤h+receipt a u.n es j r := by
  induction trace with
  | done out ok => exact ⟨_,_,out,ok,Nat.le_add_right _ _⟩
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
  | @apply S T o es h pc ret D n r i j x H X site buf arg out pre space _ ih =>
    obtain ⟨front,back,rfl,rfl⟩:=site
    obtain ⟨Y,p,le,v,fm,run⟩:=nativeEdit sc C H weights buf arg out pre space
    obtain ⟨t,_,g,ok,cost⟩:=ih Y v fm
    refine ⟨t,_,run.append g,ok,?_⟩
    rw [receipt_cons];omega

#print axioms Session.run
end WordRAM.FieldCPU
