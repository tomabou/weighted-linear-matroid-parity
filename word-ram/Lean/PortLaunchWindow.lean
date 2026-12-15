import PortLaunchFence
import PortBitmap
import PortStamped
import StencilPivotWindow

/-! Frame for the physical row / column bitmap writer. Only scratch
indices 10…26 and the two freshly allocated N-word banks can change.
In particular neither persistent manifest nor signed bank is lost. -/
namespace PortLaunch
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart
open TensorBlocks (Table)
open StencilPort (header)
open StencilPivotCursor (key)
open StencilStartup (directory)

variable {F P : Type} {x y z : Ctrl F P} {k p N : Nat}

structure Window (p N : Nat) (x y : Ctrl F P) : Prop where
  keep : ∀ i, i<10 ∨ 27≤i → i<p ∨ p+2*N≤i → y.index i=x.index i
  field : y.field=x.field
  value : y.value=x.value
  result : y.result=x.result

theorem Still.window (a : Still x y) (p N : Nat) : Window p N x y :=
  ⟨fun i q _ => a.ix i q,a.field,a.value,a.result⟩

theorem Window.trans (a : Window p N x y) (b : Window p N y z) : Window p N x z :=
  ⟨fun i q d => (b.keep i q d).trans (a.keep i q d),
    b.field.trans a.field,b.value.trans a.value,b.result.trans a.result⟩

theorem Window.set (a : Window p N x y) (ok : (10 ≤ k ∧ k < 27) ∨ (p ≤ k ∧ k < p+2*N))
    (v : Nat) : Window p N x (setI y k v) :=
  ⟨fun i q d => (set_ne _ _ (by omega)).trans (a.keep i q d),a.field,a.value,a.result⟩

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {D : Job F P} {t : Table}

theorem room (t : Table) (D : Job F P) :
    key (directory t D.u.n) D.N + 2 ≤ queueBase t D.u ∧
    header t+8 ≤ queueBase t D.u ∧ 27 ≤ queueBase t D.u := by
  have := StencilQuiet.low t
  unfold StencilPivotCursor.key directory queueBase flags archive Job.N
  omega

variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
theorem Window.fresh (a : Window (queueBase t D.u) D.N x y) (h : Fresh t D x)
    (hi : queueBase t D.u+2*D.N ≤ x.index (header t+1)) :
    Fresh t D y := by
  obtain ⟨lo,r,_⟩ := room t D
  have high := StencilQuiet.low t
  have b := (PortWeighted.started (price:=skip)
    (y:=jump x (addr (readyBody t skip))) rfl ((Still.refl x).jump _ |>.fresh h)).buffer
  have keep := StencilPivotWindow.keep (y:=tape y) b
    (fun i q => by
      change i<7 ∨ i=9 ∨ (header t≤i ∧ i<key (directory t D.u.n) D.N) ∨ x.index (header t+1)≤i at q
      exact a.keep _ (by omega) (by omega))
    (fun i _ => congrFun a.field i)
  refine ⟨h.signed.move a.value,a.result.trans h.result,keep.live,keep.directory,keep.ptr,
    (a.keep _ (by omega) (by omega)).trans h.base,?_⟩
  exact fun i hi j hj => (congrFun a.field _).trans (h.data i hi j hj)

omit [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem Window.guard (a : Window (queueBase t D.u) D.N x y) :
    PortPeelABI.Guard t D.N (directory t D.u.n) (queueBase t D.u) (tape x) (tape y) := by
  obtain ⟨lo,r,_⟩ := room t D
  have high := StencilQuiet.low t
  have v : 27 ≤ key (directory t D.u.n) D.N := by unfold StencilPivotCursor.key directory;omega
  exact ⟨Nat.le_of_eq (a.keep (header t+1) (by omega) (by omega)).symm,
    fun _ l _ q => a.keep _ (by omega) q,fun _ _ _ => congrFun a.field _⟩

omit [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem Low.archive (a : Low x y) (h : PortRelease.Archive t D.u D.d
    (PortPivot.phase2 D.u D.d).B x) :
    PortRelease.Archive t D.u D.d (PortPivot.phase2 D.u D.d).B y := by
  have hi := archiveMin t D.positive
  have big := StencilQuiet.low t
  have s := (Storage.move (y:=y) ⟨h.metadata,h.flags⟩
    (fun i lo _ => a.ix i (by omega)))
  exact ⟨s.manifest,s.status,by rw [a.ix _ (by omega)];exact h.room⟩

omit [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem Window.archive (a : Window (queueBase t D.u) D.N x y)
    (h : PortRelease.Archive t D.u D.d (PortPivot.phase2 D.u D.d).B x) :
    PortRelease.Archive t D.u D.d (PortPivot.phase2 D.u D.d).B y := by
  have hi := archiveMin t D.positive
  have big := StencilQuiet.low t
  have low := (room t D).2.1
  have s := (Storage.move (y:=y) ⟨h.metadata,h.flags⟩
    (fun i lo l => a.keep i (by omega) (.inl l)))
  exact ⟨s.manifest,s.status,by rw [a.keep _ (by omega) (by omega)];exact h.room⟩

#print axioms Still.window
#print axioms Window.trans
#print axioms Window.set
#print axioms room
#print axioms Window.fresh
#print axioms Window.guard
#print axioms Low.archive
#print axioms Window.archive

end PortLaunch
