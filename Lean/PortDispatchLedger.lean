import PortDispatch

/-!
One fixed dispatch body and its transcript charge. The body and the
return address are independent of the next requested operation.
The guard for every inverse is recovered from the certified transcript.
An optional isolated-event form derives strict progress and all four
prefix inclusions rather than postulating them.
-/
namespace PortDispatchLedger
open Lean.Grind PortBill PortPrefix PortStoreABI PortRankLedger PortDispatch
open StencilCode (Runs)
open StencilRelink (Buffer)
open RollCode (Tape pack)
open RollKernel (Recipe)
open FiveStore (Store)
open FiveBound (width)
open PortStencilPortal (wrap)
open PhaseMachine (Bill)
open ParityCode ParityRectRun

variable {F P : Type} [Field F] [DecidableEq F] {x : Tape F}
  {s : Store F} {before after : Book F P} {m n D tag k c j R : Nat} {bill : Bill}
  (a : Recipe .rect (2*k) (4*k+1))

def minimum := 20*PortGraftLedger.minimum a
def kernel (n : Nat) := StencilRepeat.fee a (physical n)
def body (ret : Nat) (front back : Program) := wrap (cmd a) ret front back

theorem rate (hn : 0<n) :
    kernel a n^(2*k) ≤ StencilRepeat.coeff a 64^(2*k)*n^(4*k+1) := PortRankLedger.rate n a hn

theorem cover (deg : Nat) (hc : minimum a≤c)
    (sub : 1+j≤cost bill (PortFuel.prices n (PortGraftLedger.minimum a) deg R)) :
    1+(j+18)≤cost bill (PortFuel.prices n c deg R) := by
  rw [PortFuel.scale] at sub ⊢
  apply Nat.le_trans _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right ((n.log2+1)^deg) hc))
  unfold minimum
  rw [Nat.mul_assoc 20,Nat.mul_assoc 20]
  unfold PortAdaptive.factor at sub
  omega

structure Isolated (before after : Book F P) (tag : Nat) : Prop where
  outer : before.log.outer=after.log.outer
  inner : before.log.inner=after.log.inner
  reads : tag≠0 → before.log.queries=after.log.queries

theorem strict (h : Call n D s before after x tag) (only : Isolated before after tag) :
    Extends before after ∧ size after=size before+1 := by
  have aux {o : FiveStore.Op F} (e : Added n before after s o)
      (read : before.log.queries=after.log.queries) :
      Extends before after ∧ size after=size before+1 := by
    refine ⟨⟨e.start,⟨[o],e.edit.symm⟩,by rw [read];exact List.prefix_refl _,
      by rw [only.outer];exact List.prefix_refl _,by rw [only.inner];exact List.prefix_refl _⟩,?_⟩
    simp only [size,read,e.edit,only.outer,only.inner,List.length_append,List.length_cons,List.length_nil]
    omega
  cases h with
  | read seen _ _ =>
    refine ⟨⟨seen.same,by rw [seen.edits];exact List.prefix_refl _,⟨_,seen.read.symm⟩,
      by rw [seen.outer];exact List.prefix_refl _,by rw [seen.inner];exact List.prefix_refl _⟩,?_⟩
    simp only [size,seen.edits,seen.outer,seen.inner,seen.read,List.length_append,
      List.length_cons,List.length_nil]
    omega
  | reset e => exact aux e (only.reads (by decide))
  | graft col e _ => exact aux e (only.reads (by cases col <;> decide))
  | @edit kind o e _ =>
    apply aux e (only.reads _)
    cases kind with
    | rank => decide
    | retire col => cases col <;> decide

variable [IntModule P] [LE P] [DecidableLE P] [DecidableEq P] [Std.IsLinearOrder P]
  [OrderedAdd P]

theorem run (hn : 0<n) (hc : minimum a≤c) (deg : Nat)
    (h : Call n D s before after x tag) (eq : x.ix 17=tag)
    (ok : Certified m n after) (grows : Extends before after) (mode : Billed n before after bill)
    (b : Buffer a.tab s (physical n) (width n) D x) :
    ∃ y j, Runs (cmd a) x y j ∧
      1+j≤cost bill (PortFuel.prices n c deg (kernel a n)) ∧ Returned a.tab n D tag after x y := by
  have low := (PortGraftLedger.covers a).2.1
  cases h with
  | read seen hi hj =>
    obtain ⟨y,e,l,f,v⟩ := PortDispatch.read a n b eq hi hj
    have cap := PortBufferLedger.payRead a hn low deg (kernel a n) (seen.due mode)
    exact ⟨y,_,e,cover a deg hc cap,s,seen.store ok,l,f,fun _ => by rw [v,seen.dense]⟩
  | reset added =>
    obtain ⟨y,e,l,f⟩ := PortDispatch.reset a n b eq
    have step : FiveStoreBudget.tick (width n) s .reset=some (FiveStore.reset s,1) :=
      PortResetLedger.Trigger.tick_eq .manual
    have cap := PortBufferLedger.payReset a hn low deg (added.due ok step mode).2
    have stored := added.result step
    rw [←added.resets ok step] at stored
    exact ⟨y,_,e,cover a deg hc cap,_,stored,l,f,fun h => by cases h⟩
  | @edit kind o added actual =>
    obtain ⟨y,z,j,step,e,l,f⟩ := PortDispatch.edit a n b actual eq
    have cap := PortEditLedger.pay a hn low deg actual.credit (added.due ok step mode)
    have stored := added.result step
    rw [←added.resets ok step] at stored
    refine ⟨y,_,e,cover a deg hc cap,z,stored,l,f,?_⟩
    intro t
    cases kind with
    | rank => cases t
    | retire col => cases col <;> cases t
  | graft col added args =>
    obtain ⟨z,step,_,_,stored,_⟩ := PortGraftCredit.found hn added ok
    obtain ⟨y,e,l,f⟩ := PortDispatch.graft a n b args step eq
    have cap := PortGraftLedger.pay a hn (Nat.le_refl _) (PortGraftCredit.invoiceGraft added grows mode)
      deg (kernel a n)
    exact ⟨y,_,e,cover a deg hc cap,z,stored,l,f,fun h => by cases col <;> cases h⟩

theorem execute (ret : Nat) (sc : Scalars P) (input : Input F P) (ctrl : Ctrl F P)
    (front back : Program) (hn : 0<input.n) (hc : minimum a≤c) (deg : Nat)
    (h : Call input.n D s before after x tag) (eq : x.ix 17=tag)
    (ok : Certified input.m input.n after) (grows : Extends before after)
    (mode : Billed input.n before after bill)
    (b : Buffer a.tab s (physical input.n) (width input.n) D x) :
    ∃ y i, Segment (PortController.step (body a ret front back) sc input)
      (pack ctrl x (PortStencilNext.addr front)) (pack ctrl y ret) i ∧
      i ≤ cost bill (PortFuel.prices input.n c deg (kernel a input.n)) ∧
      Returned a.tab input.n D tag after x y := by
  obtain ⟨y,_,e,w,out⟩ := run a hn hc deg h eq ok grows mode b
  obtain ⟨i,g,r⟩ := paid ret sc input ctrl front back e w
  exact ⟨y,i,g,r,out⟩

theorem next (ret : Nat) (sc : Scalars P) (input : Input F P) (ctrl : Ctrl F P)
    (front back : Program) (hn : 0<input.n) (hc : minimum a≤c) (deg : Nat)
    (h : Call input.n D s before after x (x.ix 17))
    (ok : Certified input.m input.n after) (only : Isolated before after (x.ix 17))
    (b : Buffer a.tab s (physical input.n) (width input.n) D x) :
    Extends before after ∧ size after=size before+1 ∧
    ∃ y i, Segment (PortController.step (body a ret front back) sc input)
      (pack ctrl x (PortStencilNext.addr front)) (pack ctrl y ret) i ∧
      i ≤ cost (diff (spent input.n after) (spent input.n before))
        (PortFuel.prices input.n c deg (kernel a input.n)) ∧
      Returned a.tab input.n D (x.ix 17) after x y := by
  obtain ⟨g,s⟩ := strict h only
  exact ⟨g,s,execute a ret sc input ctrl front back hn hc deg h rfl ok g (Or.inl rfl) b⟩

#print axioms rate
#print axioms strict
#print axioms run
#print axioms execute
#print axioms next
end PortDispatchLedger
