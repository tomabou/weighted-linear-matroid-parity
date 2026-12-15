import WordFieldOffsets
import WordFieldIdentity
import WordGaugeBootDirectory
/-! Compose the winning bid, direct-name mask and ordered front-line
descriptors with a physically addressed rank-zero buffer. -/
namespace WordRAM.FieldCPU
open Ordinary Native ParityCode Lean.Grind ParityRectRun
open Address (price static Bounded)
open RollCode (pack Tape)
set_option maxHeartbeats 2000000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {b f n j k pc : Nat} {sc : Scalars P} {u : Input F P}
  {C : Codec F f} {H : File b} {weights : Ix b→ Word b}
  {x y z : Ctrl F P} {q : List Code} {o : Out b f}


namespace Gauss
open StencilCode
open PortChart (Job)
open StencilPort (header)
open StencilStartup (directory)
open RollCode (setI setF)
variable {D : Job F P} {T : TensorBlocks.Table} {X Y Z : Tape F} {A B N i j m ret : Nat}

open PortController (grand)
open ParityPriceDigits (count)
open PortPivot (trail lead)

variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {prog : PortChart.Cmd}
open Native.Pane (Directory address)
open PortPivot (phase2)
open StencilRelink (Buffer)

abbrev View (b n : Nat) (T : TensorBlocks.Table) (D : Job F P) (y : Ctrl F P) (X : Tape F) :=
  Native.Pane.Directory b n (arena T D) D.N X (initial T D y).line id

theorem preserve (old : View b n T D y X) (source : PortWeighted.Started T prog D y)
    (keep : ∀i,arena T D+11*D.N≤i → i<arena T D+16*D.N → Y.ix i=X.ix i) :
    View b n T D y Y := by
  have bound (i : Nat) (m : i∈(initial T D y).line.desk.shelf.axes) :
      i<D.N := Nat.lt_of_lt_of_le (((faces source).2.2.2.1 i).mp m) D.dim
  refine ⟨old.lo,old.hi,old.cap,?_,?_,?_,?_⟩
  · intro i m
    have a:=old.hdr i m
    have hi:=bound i m
    refine ⟨a.base,a.endAt,a.cap,?_,?_,?_,a.limit⟩
    all_goals
      rw [keep _ (by unfold address id;omega) (by unfold address id;omega)]
      first | exact a.block | exact a.row | exact a.label
  · intro i hi m
    rw [keep _ (by unfold address;omega) (by unfold address;omega)]
    exact old.absent _ hi m
  · intro i m
    have := bound i m
    rw [keep _ (by unfold Native.Pane.key;omega) (by unfold Native.Pane.key;omega)]
    exact old.ptr _ m
  intro j i m
  have l:=(List.getElem?_eq_some_iff.mp m).choose
  rw [(faces source).2.2.2.2] at l
  have :=D.dim
  rw [keep _ (by unfold Native.Pane.order;omega) (by unfold Native.Pane.order;omega)]
  exact old.list _ _ m

def bind (T : TensorBlocks.Table) := heads T ;;ₜ Native.Pane.Boot.cmd ;;ₜ .atom (.mov 4 17)

theorem arrange (a : Mapped D X) (l : D.header=header T)
    (source : PortWeighted.Started T prog D y)
    (hi : arena T D+16*D.N≤n) (cap : Small b n) :
    ∃ Y,Runs (bind T) X Y (180*D.N+137) ∧ Mapped D Y ∧ View b n T D y Y := by
  obtain ⟨U,r,h⟩:=offsets a l
  have lo : 64≤arena T D+11*D.N := (gap D l).1
  have start : Native.Pane.Boot.Start (arena T D) D.N U:=⟨by omega,h.ptr,h.next,h.key⟩
  obtain ⟨V,g,m,k,w⟩:=Native.Pane.Boot.run _ _ _ _ _ D.even D.offer D.dim start
    h.cnt h.total h.line h.mate h.top h.rot
  obtain ⟨row,col,block,live,len⟩:=(faces source)
  have nd:= (PortLaunch.launchedAxes (WordRelative.normalized source)).2.nodup_iff.mp List.nodup_range
  have d : View b n T D y V:=w.directory start hi cap h.tags D.dim row col nd
    (Nat.le_trans (Nat.le_of_eq len) D.dim) live (fun i _=>block i)
  let Z:=act V (.mov 4 17)
  have fixed (i : Nat) (h : i≠4): Z.ix i=V.ix i:=ite_eq_right h
  have eq (i : Nat) (e : 28≤i) (f : i<64) : Z.ix i=X.ix i :=
    (fixed i (by omega)).trans ((k i (by omega)).trans (h.high i e (by omega)))
  have same : Z.mem=X.mem:=m.trans h.same
  refine ⟨Z,(r.seq (g.seq (Runs.atom V (.mov 4 17)))).mono (by omega),⟨?_,?_,?_,
    (eq 30 (by decide) (by decide)).trans a.line,(eq 31 (by decide) (by decide)).trans a.top,
    (eq 32 (by decide) (by decide)).trans a.mate,(eq 37 (by decide) (by decide)).trans a.size,
    (eq 38 (by decide) (by decide)).trans a.base,(eq 39 (by decide) (by decide)).trans a.dest,
    (eq 41 (by decide) (by decide)).trans a.logical,(eq 43 (by decide) (by decide)).trans a.last,
    (eq 49 (by decide) (by decide)).trans a.lead,(eq 50 (by decide) (by decide)).trans a.trail,
    (congrFun same _).trans a.zero,fun i e j f=>(congrFun same _).trans (a.chart i e j f)⟩,
    preserve d source (fun _ e _=>fixed _ (by omega))⟩
  · exact (k 0 (by omega)).trans h.height
  · exact (k 17 (by omega)).trans h.cnt
  exact (k 6 (by omega)).trans h.endAt

#print axioms arrange
end Gauss
end WordRAM.FieldCPU
