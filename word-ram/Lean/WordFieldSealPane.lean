import WordFieldDimension
import WordGaugeBootActual
/-! Numeric boot to dimension archive. The sparse header is indexed by
physical slot, not by active-list ordinal. -/
namespace WordRAM.FieldCPU.Seal
open Lean.Grind StencilCode
open RollCode (Tape setI)
open PortBill (physical)
open ParityPriceDigits (count)
open StencilPort (header)
open StencilStartup (directory)
set_option maxHeartbeats 2400000
set_option maxRecDepth 7200
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {X Y Z : Tape F} {d p n k m N i j D a : Nat} {T : TensorBlocks.Table}
  {u : ParityCode.Input F P}

open Native.Pane (Directory)
open WordRelative.Source (boot Good seed)
open ParityCode (Scalars Ctrl)
open Ordinary (Codec)
open Native (Code File)
open StencilRelink (Buffer)
open RollCode (pack)
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f ret : Nat} {sc : Scalars P} {z : Ctrl F P} {s : ForestLine.Executable.Frontline F P}
  {front back : List Code} {K : FiveStore.Store F} {w : Nat}

theorem Frame.buffer (l : Frame D N X Y) (buf : Buffer T K N w D X)
    (room : D+64*N≤X.ix (header T+1)) (pos : 2≤N) (lo : header T≤D) :
    Buffer T K N w D Y := by
  have hi : 22≤header T := by unfold header;omega
  apply Arena.preserve buf _ l.1
  intro j m
  unfold Arena.pinned at m
  exact l.2 j (by omega) (by unfold slot;omega) (by unfold slot;omega)

theorem Frame.pane (l : Frame D N X Y) (v : Directory b n D N X s id)
    (live : ∀ i,i∈s.desk.shelf.axes ↔ i<PortController.span u)
    (len : s.desk.shelf.axes.length=PortController.span u) (wide : PortController.span u<N) :
    Directory b n D N Y s id := by
  have lo:=v.lo
  have keep (j : Nat) (lower : D+11*N≤j) (upper : j<D+16*N) : Y.ix j=X.ix j:=by
    exact l.2 j (by omega) (by unfold slot;omega) (by unfold slot;omega)
  refine ⟨v.lo,v.hi,v.cap,?_,?_,?_,?_⟩
  · intro i m
    have a:=v.hdr i m
    have hi:=(live i).mp m
    refine ⟨a.base,a.endAt,a.cap,?_,?_,?_,a.limit⟩
    all_goals
      rw [keep _ (by unfold Native.Pane.address id;omega) (by unfold Native.Pane.address id;omega)]
      first | exact a.block | exact a.row | exact a.label
  · intro i hi m
    rw [keep _ (by unfold Native.Pane.address;omega) (by unfold Native.Pane.address;omega)]
    exact v.absent _ hi m
  · intro i m
    have := (live i).mp m
    rw [keep _ (by unfold Native.Pane.key;omega) (by unfold Native.Pane.key;omega)]
    exact v.ptr _ m
  intro j i m
  have e:=(List.getElem?_eq_some_iff.mp m).choose
  rw [len] at e
  rw [keep _ (by unfold Native.Pane.order;omega) (by unfold Native.Pane.order;omega)]
  exact v.list _ _ m

theorem marks (v : Directory b n D N X s id)
    (live : ∀ i,i∈s.desk.shelf.axes ↔ i<PortController.span u) (wide : PortController.span u<N) :
    labels D N (PortController.span u) X := by
  refine ⟨fun i m=>?_,?_⟩
  · have a:=v.hdr i ((live i).mpr m)
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq a.label) (Nat.lt_trans m wide)
  refine v.absent (PortController.span u) wide ?_
  rintro ⟨i,mi,rfl⟩
  exact (Nat.lt_irrefl _) ((live _).mp mi)

theorem bootRun (big : 4≤u.m) (even : u.m%2=0) (legal : u.Legal)
    (ok : Good T sc u (boot T sc u))
    (a : PortController.Written sc u z (PortController.grand u))
    (win : PortPivot.Winner u z (PortPivot.record z))
    (launch : Gauss.Result T u z b n (seed ok).x.line X) :
    ∃ Y, Runs (save T) X Y (fee u.n) ∧ Frame (directory T u.n) (physical u.n) X Y ∧
      kept (directory T u.n) (physical u.n) u Y ∧ Gauss.Result T u z b n (seed ok).x.line Y := by
  obtain ⟨v,g,r,m⟩:=launch
  obtain ⟨J,y,h,e,_,_,data⟩:=Native.Pane.Boot.actual big even legal ok a win
  have existsAxes : (∀i,i∈(seed ok).x.line.desk.shelf.axes ↔ i<PortController.span u) ∧
      (seed ok).x.line.desk.shelf.axes.length=PortController.span u:=by
    rw [data,←e]
    exact (Gauss.faces h).2.2.2
  have pos : 2≤physical u.n :=by have:=legal.2.1;unfold physical;omega
  have lo : header T≤directory T u.n:=by unfold directory;omega
  have wide : PortController.span u<physical u.n:=by have:=legal.2.1;unfold PortController.span physical;omega
  have l:=marks v existsAxes.1 wide
  obtain ⟨Y,run,f,k⟩:=saveRun legal even g.live.dim l
  refine ⟨_,run,f,k,f.pane v existsAxes.1 existsAxes.2 wide,f.buffer g r pos lo,?_,m⟩
  rw [f.2 _ (by unfold header;omega) (by unfold slot directory;omega)
    (by unfold slot directory;omega)]
  exact r

#print axioms bootRun
end WordRAM.FieldCPU.Seal
