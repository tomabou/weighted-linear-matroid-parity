import PortScrubSwitch

/-! After the recursive prefix has finished, the stack top names
a ready job and popping it pays exactly one descriptor. -/
namespace PortScrub
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortChart.Exit.Sweeper (Cue Plays stage deck card order lane Within)
open PortChart.Exit.Sweeper.Driver (words tag program price)
open TensorBlocks (Table)
open StencilPort (header)
open ForestLine.Executable (Desk Frontline)
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z w v : Ctrl F P} {u : Input F P} {t : Table}
  {a b e : Cue} {cs ds es ls rs ps qs : List Cue} {D : Nat→Nat}
  {N T M B A n R i j k l p q : Nat} {f : Frontline F P}

theorem Rendered.after (h : Rendered x y (cell M e.target) e)
    (state : Cursor N M (k+1) x cs ps) (agenda : Agenda es cs ps)
    (g : DAG N D es) (mem : e∈ps) (done : Done qs e.target)
    (smaller : qs⊆ps) (part : ∀ b∈ps,b=e ∨ b∈qs) :
    Cursor N M k y (cs++[e]) qs := by
  have l := state.origin
  have loc := state.last
  have raw (i : Nat) (lo : M≤i) (up : i<pad M N) (away : i≠cell M e.target) :
      y.index i=x.index i :=
    h.same i (by unfold Outside;omega) away (by unfold pad at up;unfold post at loc;omega)
  have endptr := h.cursor
  rw [loc] at endptr
  have typed : Sheet N M y qs := by
    refine ⟨?_,?_,?_⟩
    · intro i hi
      rw [raw _ (by unfold cell;omega) (by unfold cell pad;omega) (by unfold cell;omega)]
      exact state.sheet.names i hi
    · intro b m
      have d := state.sheet.live b (smaller m)
      have ne := done b m
      have hi := agenda.stored g b (smaller m)
      exact ⟨(raw _ (by unfold cell;omega) (by unfold cell pad;omega)
        (by unfold cell;omega)).trans d.parent,
        (raw _ (by unfold cell;omega) (by unfold cell pad;omega)
          (by unfold cell;omega)).trans d.gate,
        (raw _ (by unfold cell;omega) (by unfold cell pad;omega)
          (by unfold cell;omega)).trans d.flag⟩
    intro i hi all
    by_cases q : i=e.target
    · rw [q,h.zero]
    rw [raw _ (by unfold cell;omega) (by unfold cell pad;omega) (by unfold cell;omega)]
    apply state.sheet.drop _ hi
    intro b mb
    rcases part _ mb with rfl|r
    · exact fun eq=>q eq.symm
    exact all _ r
  have bound := agenda.stored g _ mem
  have lo (i : Nat) (hi : i<13) : y.index i=x.index i :=
    h.same _ (by unfold Outside;omega) (by unfold cell;omega) (by unfold post at loc;omega)
  refine ⟨typed,l,(lo _ (by decide)).trans state.zero,(lo _ (by decide)).trans state.floor,
    ?_,?_,?_⟩
  · rw [h.top,state.top];omega
  · rw [List.length_append,List.length_singleton];omega
  apply emitted _ _
  · rw [←loc];exact h.line
  apply recordKeep state.text
  intro i a b
  exact h.same _ (by unfold Outside post at *;omega)
    (by unfold post at a;unfold cell;omega) (.inl (by omega))

theorem Rendered.safe (h : Rendered x y (cell M e.target) e)
    (state : Cursor N M (k+1) x cs ps) (agenda : Agenda es cs ps)
    (g : DAG N D es) (mem : e∈ps) (depth : k<N) : Stable N M k x y := by
  refine ⟨?_,h.field,h.val,h.res⟩
  intro i out room
  have hi := agenda.stored g _ mem
  have endptr := state.last
  have used := agenda.bound g
  have size := List.length_pos_of_mem mem
  unfold stop pad at room
  unfold post at endptr
  exact h.same i out (by unfold cell;omega) (by omega)

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

theorem issue (sc : Scalars P) (u : Input F P)
    (g : DAG N D es) (agenda : Agenda es cs ps) (h : Cursor N M (k+1) x cs ps)
    (mem : e∈ps) (done : Done ps e.stem) (depth : k<N)
    (fromStack : x.index (pad M N+k)=cell M e.target) :
    ¬test x (.le 13 12) ∧ ∃ y qs,Runs sc u render x y 21 ∧ Stable N M k x y ∧
      Cursor N M k y (cs++[e]) qs ∧ Agenda es (cs++[e]) qs ∧ Done qs e.target ∧
      qs⊆ps ∧ ∀ b∈ps,b=e ∨ b∈qs := by
  have data := h.sheet.live _ mem
  have top := h.top
  have l := h.origin
  have legal := g.legal _ (agenda.pending mem)
  have sm := legal.2.2
  have rt := legal.2.1
  have last := h.last
  obtain ⟨y,r,effect⟩ := renderRun sc u (e:=e)
    (by unfold pad at top;omega : 128≤x.index 13-1) (by unfold cell;omega)
    (by unfold post at last;unfold cell;omega)
    (by rw [top,show pad M N+(k+1)-1=pad M N+k by omega];exact fromStack)
    data.parent (by unfold cell;omega) (h.sheet.names _ rt) (h.sheet.names _ sm)
    data.gate data.flag h.zero
  obtain ⟨qs,next,a,b,c⟩ := agenda.promote g mem done
  exact ⟨by rw [test,h.floor,top];omega,y,qs,r,effect.safe h agenda g mem depth,
    effect.after h agenda g mem a b c,next,a,b,c⟩

#print axioms Rendered.after
#print axioms Rendered.safe
#print axioms issue

end PortScrub
