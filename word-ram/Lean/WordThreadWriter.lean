import WordThreadAlias
import WordFieldArena
/-! A five-operation scatter plus two loop instructions writes all
live sender aliases from the current address stream. Non-senders
scatter to one reserved sink and need not be compacted. -/
namespace WordRAM.Native.Consult.Alias.Writer
open Ordinary ParityCode Lean.Grind FieldCPU Threaded Mixed
open ForestLine.Executable WordFredman
open PortChart.Exit.RoundState.Rotor ParityGuard
open StencilRelink (Frame Buffer)
open RollCode (Tape pack)
open PortBill (physical)
open FiveBound (width)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f pc n k D ret top i j hit miss emptyPc m d u A R w addr base : Nat}
  {inp : Input F P} {x : Ctrl F P} {X : Tape F}
  {C : Codec F f} {σ τ : State b f} {H : File b} {weights : Ix b → Word b}
  {S : FiveStore.Store F} {prog : List Code} {a : RollKernel.Recipe .rect (2*k) (4*k+1)}
  {s : Sheet F P} {name : Nat → Nat} {sc : Scalars P} {T : TensorBlocks.Table}
  {h : Enabled T sc inp s} {role : Role} {o vv : Nat → Int}
  {xs : List Cell} {owner : Cell → Nat} {dec : Coord → Option Nat}
  {M : Nat → Int} {V : Store}
open StencilCode ParityMachine
open RollCode (setI)
variable {Q : Roster.Slots} {Y Z : Tape F} {N B E t sink : Nat}

abbrev quiet (i : Nat) := i≠7 ∧ i≠8 ∧ i≠17 ∧ i≠18
def body := [Atom.get 17 7,.get 18 8,.save 17 18,.inc 7,.inc 8]
def cmd := StencilCode.Cmd.loop 7 10 (block body)

theorem one (X : Tape F) (hi : 27≤X.ix 8) (dest : 27≤X.ix (X.ix 7)) :
    let Y := after X body
    (∀ i, quiet i → i≠X.ix (X.ix 7) → Y.ix i=X.ix i) ∧ Y.mem=X.mem ∧
    Y.ix 7=X.ix 7+1 ∧ Y.ix 8=X.ix 8+1 ∧ Y.ix (X.ix (X.ix 7))=X.ix (X.ix 8) := by
  have h : X.ix 8≠17 := by omega
  have a : 7≠X.ix (X.ix 7) := by omega
  have b : 8≠X.ix (X.ix 7) := by omega
  refine ⟨?_,rfl,?_,?_,?_⟩
  · rintro i ⟨q,r,s,t⟩ f; simp [body,after,act,setI,ParityMachine.put,q,r,s,t,f]
  · simp [body,after,act,setI,ParityMachine.put,a]
  · simp [body,after,act,setI,ParityMachine.put,b]
  simp [body,after,act,setI,ParityMachine.put,h,Ne.symm a,Ne.symm b]

structure Space (s : Sheet F P) (Q : Roster.Slots) (D N B E sink : Nat)
    (X : Tape F) (name : Nat→Nat) : Prop where
  lo : D+16*N≤B
  count : s.line.desk.shelf.axes.length≤N
  finite : ∀i∈s.line.desk.shelf.axes, i<N ∧ name i<N
  handle : ∀ i, s.line.desk.s.g.role i=.plus → B≤Q.sender i ∧ Q.sender i<E ∧ Q.sender i≠sink
  pad : B≤sink ∧ sink<E
  start : X.ix 8=D+15*N
  source : 27≤X.ix 7
  stop : X.ix 10=X.ix 7+s.line.desk.shelf.axes.length
  apart : X.ix 10≤B ∨ E≤X.ix 7
  parallel : ∀ j i, s.line.desk.shelf.axes[j]?=some i →
    X.ix (X.ix 7+j) = if s.line.desk.s.g.role i=.plus then Q.sender i else sink

structure Progress (s : Sheet F P) (Q : Roster.Slots) (D N B E : Nat)
    (X Y : Tape F) (name : Nat→Nat) (t : Nat) : Prop where
  keep : ∀i, quiet i → (i<B ∨ E≤i) → Y.ix i=X.ix i
  same : Y.mem=X.mem
  src : Y.ix 7=X.ix 7+t
  dst : Y.ix 8=X.ix 8+t
  value : ∀j<t, ∀ i, s.line.desk.shelf.axes[j]?=some i → s.line.desk.s.g.role i=.plus →
    Y.ix (Q.sender i)=Pane.address D N (name i)

theorem Progress.step (p : Roster.Common h Q role dec R w m M V o owner)
    (dir : Pane.Directory b n D N X s.line name)
    (use : Space s Q D N B E sink X name)
    (pr : Progress s Q D N B E X Y name t) (lt : t<s.line.desk.shelf.axes.length) :
    Y.ix 7<Y.ix 10 ∧ ∃ Z, Runs (block body) Y Z 5 ∧ Progress s Q D N B E X Z name (t+1) := by
  let r := s.line.desk.shelf.axes[t]
  have er : s.line.desk.shelf.axes[t]?=some r := List.getElem?_eq_getElem lt
  have ⟨lo,count,_,span,pad,start,low,stop,apart,lane⟩ := use
  have bound := dir.lo
  have left := pr.src
  have right := pr.dst
  have handle : Y.ix (Y.ix 7)=(if s.line.desk.s.g.role r=.plus then Q.sender r else sink) := by
    rw [left,pr.keep _ (by unfold quiet;omega) (by omega),lane _ _ er]
  have range : B≤Y.ix (Y.ix 7) ∧ Y.ix (Y.ix 7)<E := by
    rw [handle];split
    · have := span r (by assumption);omega
    exact pad
  have header : Y.ix (Y.ix 8)=Pane.address D N (name r) := by
    rw [right,start,pr.keep _ (by unfold quiet;omega) (by omega)]
    exact dir.list _ _ er
  obtain ⟨keep,mem,a,c,ok⟩ := one Y (by omega) (by omega)
  refine ⟨?_,_,straight Y body,?_,mem.trans pr.same,?_,?_,?_⟩
  · rw [pr.keep 10 (by decide) (by omega)];omega
  · intro i q u;exact (keep _ q (by omega)).trans (pr.keep _ q u)
  · rw [a,left,Nat.add_assoc]
  · rw [c,right,Nat.add_assoc]
  intro j l i e hi
  by_cases eq : Q.sender i=Y.ix (Y.ix 7)
  · have same : i=r := by
      rw [handle] at eq
      split at eq
      · have hi' := p.inverse i hi
        have hr := p.inverse r (by assumption)
        unfold Roster.cells at hi' hr
        rw [eq,hr] at hi'
        exact hi'.symm
      exact False.elim ((span _ hi).2.2 eq)
    rw [eq,ok,header,same]
  have ne : j≠t := by
    intro ej
    subst j
    have ir := Option.some.inj (e.symm.trans er)
    rw [←ir,ite_eq_left hi] at handle
    exact eq handle.symm
  have ft := span _ hi
  exact (keep _ (by unfold quiet;omega) eq).trans (pr.value _ (by omega) _ e hi)

theorem scatter (p : Roster.Common h Q role dec R w m M V o owner)
    (dir : Pane.Directory b n D N X s.line name)
    (use : Space s Q D N B E sink X name) :
    ∃Y, Runs cmd X Y (7*s.line.desk.shelf.axes.length+1) ∧
        Progress s Q D N B E X Y name s.line.desk.shelf.axes.length := by
  have init : Progress s Q D N B E X X name 0 :=
    ⟨fun _ _ _ => rfl,rfl,rfl,rfl,fun _ l => False.elim (by omega)⟩
  obtain ⟨Y,r,pr⟩:=iterate (i:=7) (j:=10) (k:=5) (n:=s.line.desk.shelf.axes.length)
    (body:=block body) (fun t Y=>Progress s Q D N B E X Y name t) init
    (fun _ lt _ pr=>pr.step p dir use lt)
    (by
      intro Y pr
      have := dir.lo
      have := use.lo
      rw [pr.keep 10 (by decide) (by omega),use.stop,pr.src]
      exact Nat.le_refl _)
  refine ⟨Y,r.mono ?_,pr⟩
  rw [Nat.mul_comm 7];exact Nat.le_refl _

theorem Progress.directory (dir : Pane.Directory b n D N X s.line name)
    (use : Space s Q D N B E sink X name) (pr : Progress s Q D N B E X Y name t) :
    Pane.Directory b n D N Y s.line name := by
  have lo := dir.lo
  have hi := use.lo
  refine ⟨lo,dir.hi,dir.cap,?_,?_,?_,?_⟩
  · intro i mi
    have range := use.finite _ mi
    have a := dir.hdr i mi
    have main (j : Nat) (l : j≤2) :
        Y.ix (Pane.address D N (name i)+j)=X.ix (Pane.address D N (name i)+j) :=
      pr.keep _ (by unfold quiet Pane.address;omega) (by unfold Pane.address;omega)
    refine ⟨a.base,a.endAt,a.cap,(main 0 (by decide)).trans a.block,?_,
      (main 2 (by decide)).trans a.label,a.limit⟩
    rw [main 1 (by decide)];exact a.row
  · intro z l absent
    exact (pr.keep _ (by unfold quiet Pane.address;omega) (by unfold Pane.address;omega)).trans
      (dir.absent _ l absent)
  · intro i mi
    have range := use.finite _ mi
    exact (pr.keep _ (by unfold quiet Pane.key;omega) (by unfold Pane.key;omega)).trans
      (dir.ptr _ mi)
  intro j i e
  have lt := (List.getElem?_eq_some_iff.mp e).1
  have := use.count
  exact (pr.keep _ (by unfold quiet Pane.order;omega) (by unfold Pane.order;omega)).trans
    (dir.list _ _ e)

theorem Progress.buffer (dir : Pane.Directory b n D N X s.line name)
    (use : Space s Q D N B E sink X name) (pr : Progress s Q D N B E X Y name t)
    {U : TensorBlocks.Table} (buf : Buffer U S N w D X) (endAt : E≤X.ix (StencilPort.header U+1)) :
    Buffer U S N w D Y := by
  have := dir.lo
  have := use.lo
  have := use.pad
  refine Arena.preserve buf (fun i pin=>pr.keep i ?_ ?_) pr.same
  · unfold quiet;unfold Arena.pinned StencilPort.header at pin
    unfold StencilPort.header at endAt;omega
  unfold Arena.pinned at pin;omega

theorem Progress.aliases (g : Roster.Sorted s Q owner xs)
    (p : Roster.Common h Q role dec R w m M V o owner)
    (dir : Pane.Directory b n D N X s.line name)
    (use : Space s Q D N B E sink X name)
    (pr : Progress s Q D N B E X Y name s.line.desk.shelf.axes.length) (cap : Small b E) :
    ∀ z∈xs, AliasHeader b n Y s.line name (owner z) z.1 := by
  apply direct g p (pr.directory dir use)
  intro i hi
  have := dir.lo
  have := use.lo
  have := use.handle i hi
  obtain ⟨j,e⟩ := List.mem_iff_getElem?.mp
    (h.reached.authorized.1.state.mounted.st.armed.ready.live.live hi)
  exact ⟨by omega, cap.down (by omega),pr.value _ (List.getElem?_eq_some_iff.mp e).1 _ e hi⟩


def cost (s : Sheet F P) := 7*s.line.desk.shelf.axes.length+1

theorem native {U : TensorBlocks.Table} {front back : List Code} {widthN : Nat}
    (g : Roster.Sorted s Q owner xs)
    (p : Roster.Common h Q role dec R w m M V o owner)
    (dir : Pane.Directory b n D N X s.line name)
    (use : Space s Q D N B E sink X name)
    (buf : Buffer U S N widthN D X) (endAt : E≤X.ix (StencilPort.header U+1))
    (pre : Start (FieldCPU.link front cmd ret back) inp (pack x X front.length) n)
    (room : Small b (n+cost s)) :
    ∃ Y j, j≤cost s ∧ Progress s Q D N B E X Y name s.line.desk.shelf.axes.length ∧
      Pane.Directory b n D N Y s.line name ∧ Buffer U S N widthN D Y ∧
      (∀ z∈xs, AliasHeader b n Y s.line name (owner z) z.1) ∧
      Start (FieldCPU.link front cmd ret back) inp (pack x Y (front.length+StencilCode.size cmd)) (n+j) ∧
      Run C (env C inp weights) (FieldCPU.link front cmd ret back)
        (FieldCPU.state C H (pack x X front.length)) (.step (FieldCPU.state C H (pack x Y ret))) (j+1) := by
  obtain ⟨Y,r,pr⟩ := scatter p dir use
  obtain ⟨j,le,start,run⟩ := FieldCPU.run sc C H weights front back ret r pre room
  have cap : Small b E := room.down (Nat.le_trans endAt (Nat.le_trans
    (pre.moves.2 _) (Nat.le_add_right _ _)))
  exact ⟨Y,j,le,pr,pr.directory dir use,pr.buffer dir use buf endAt,
    pr.aliases g p dir use cap,start,run⟩

#print axioms native
#print axioms scatter
#print axioms Progress.buffer
#print axioms Progress.aliases
end WordRAM.Native.Consult.Alias.Writer
