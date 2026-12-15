import WordThreadRoute

/-! The buffered shelf read preserves exact high memory (including
the calling loop cursor) and grows the address bound by at most its
own charge. Slots 27..41 are below the header even for the smallest
recipe. One moving cursor fits there without changing any shelf data. -/
namespace WordRAM.Native.Consult
open Ordinary Probe ParityCode Lean.Grind FieldCPU ForestLine.Executable
open StencilRelink (Frame Buffer)
open StencilQuiet (Hold Fixed)
open RollCode (Tape pack)
open PortBill (physical)
open FiveBound (width)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {b f pc n k D ret top i j miss : Nat} {u : Input F P} {x : Ctrl F P} {X : Tape F}
  {C : Codec F f} {σ τ : State b f} {H : File b} {weights : Ix b → Word b}
  {S : FiveStore.Store F} {prog : List Code} {a : RollKernel.Recipe .rect (2*k) (4*k+1)}
  {s : Frontline F P} {name : Nat → Nat}

theorem gap (t : TensorBlocks.Table) : 42≤StencilPort.header t := by
  unfold StencilPort.header RollRowRoute.fence RollRowRoute.bank;omega

def advance (X : Tape F) (l : Nat) : Tape F := {X with ix := fun k => if k=27 then l else X.ix k}

theorem advance_keep (X : Tape F) (l i : Nat) (ne : i≠27) : (advance X l).ix i=X.ix i := by
  simp [advance,ne]

theorem advanceBuffer {N w : Nat} {t : TensorBlocks.Table}
    (buf : Buffer t S N w D X) (l : Nat) :
    Buffer t S N w D (advance X l) := by
  have live := buf.live
  have g := gap t
  have lp := live.lptr
  have rp := live.rptr
  have pin : StencilQuiet.Pins t N X (advance X l) := fun i p => advance_keep _ _ _ (by omega)
  have fr : StencilQuiet.Frame t N X (advance X l) := ⟨pin,fun _ _ _ _ => rfl⟩
  refine ⟨fr.live live rfl rfl live.left live.right ?_ ?_ ?_ ?_,
    StencilQuiet.indexed pin live buf.directory,?_,buf.small⟩
  · intro i hi;exact (advance_keep _ _ _ (by omega)).trans (live.rows i hi)
  · intro i hi;exact (advance_keep _ _ _ (by omega)).trans (live.cols i hi)
  · intro i hi;exact (live.leftCoeff i hi).2.2
  · intro i hi;exact (live.rightCoeff i hi).2.2
  rw [advance_keep _ _ _ (by omega)];exact buf.ptr

theorem extended (sc : Scalars P) (H : File b) (weights : Ix b → Word b)
    (d : Display C x X σ n) (small : Small b 26) (pos : σ.pc.val=pc)
    (start : Start prog u (pack x X pc) n) (space : Small b (n+StencilRawRead.cost a.tab (width u.n)))
    (buf : Buffer a.tab S (physical u.n) (width u.n) D X)
    (site : Site prog (StencilRawRead.cmd a.tab) pc ret)
    (atRet : Lines b ret [.ordinary (.iszero (.reg 1) miss)] prog)
    (model : WordField.Model s name top S) (fit : top ≤ physical u.n)
    (mi : i ∈ s.desk.shelf.axes) (mj : j ∈ s.desk.shelf.axes)
    (rowName : index σ 20 = first s name i j)
    (colName : index σ 21 = second s name i j) :
    ∃ Y t, t ≤ StencilRawRead.cost a.tab (width u.n)+2 ∧
      Buffer a.tab S (physical u.n) (width u.n) D Y ∧
      (∀ l≥27, Y.ix l=X.ix l) ∧
      Start prog u (pack x Y pc) (n+StencilRawRead.cost a.tab (width u.n)) ∧
      Y.mem 1 = oriented s.desk (i,j) ∧
      Run C (env C u weights) prog ⟨σ,H⟩
        (.step (state C H (pack x Y (exitPC s i j ret miss)))) t := by
  obtain ⟨front,back,rfl,rfl⟩ := site
  obtain ⟨eq,pre,v,_⟩ := reloaded d small pos start buf
  obtain ⟨hi,hj,cell⟩ := orientedCell model fit mi mj
  have r : (reload X σ).ix 20=first s name i j := rowName
  have c : (reload X σ).ix 21=second s name i j := colName
  rw [←r] at hi cell
  rw [←c] at hj cell
  obtain ⟨Y,g,out,live,dir⟩ := StencilRawRead.run v.directory v.live (span u.n).2 hi hj
  obtain ⟨t,bound,next,run⟩ := FieldCPU.run sc C H weights front back ret g pre space
  have hiMem (l) (hl : 27≤l) : Y.ix l=X.ix l := by
    rw [out.fixed l (by omega)]
    simp only [reload,ite_eq_right (show ¬l<27 by omega)]
  have ptr := buf.ptr
  rw [←hiMem _ (by have := gap a.tab;omega)] at ptr
  have nextStart : Start (link front (StencilRawRead.cmd a.tab) ret back) u
      (pack x Y front.length) (n+StencilRawRead.cost a.tab (width u.n)) := by
    refine ⟨⟨Nat.le_trans start.moves.1 (Nat.le_add_right ..),
      fun l => Nat.le_trans (next.moves.2 l) (Nat.add_le_add_left bound _)⟩,
      Nat.le_trans start.prog (Nat.le_add_right ..),Nat.le_trans start.rows (Nat.le_add_right ..),
      Nat.le_trans start.pairs (Nat.le_add_right ..),Nat.le_trans start.columns (Nat.le_add_right ..)⟩
  have testRun := testCell (C:=C) (x:=x) (u:=u) (weights:=weights) (H:=H)
    Y small atRet (out.read.trans cell)
  have init : state C H (pack x (reload X σ) front.length) = ⟨σ,H⟩ := by
    unfold state;rw [eq]
  rw [init] at run
  exact ⟨Y,_,by omega,⟨live,dir,ptr,buf.small⟩,hiMem,nextStart,out.read.trans cell,run.append (.one testRun)⟩


theorem lowerDisplay {dest : Nat} (C : Codec F f)
    (start : Start prog u (pack x X pc) n) (width : Small b n) :
    Display C x X (lower b C (pack x X dest)) n := by
  have ok (l : Nat) (sl : Small b l) : index (lower b C (pack x X dest)) l = X.ix l := by
    change (idx b (X.ix (idx b l).val)).val = _
    rw [idx_eq sl];exact idx_eq (width.down (start.moves.2 l))
  refine ⟨fun l sl _ => ok l sl,rfl,rfl,?_⟩
  intro l hl
  exact Nat.le_trans (Nat.mod_le _ _) (start.moves.2 _)

theorem advanceStart (start : Start prog u (pack x X pc) n) (bound : i≤n) :
    Start prog u (pack x (advance X i) pc) n := by
  refine ⟨⟨start.moves.1,?_⟩,start.prog,start.rows,start.pairs,start.columns⟩
  intro l
  change (if l=27 then i else X.ix l) ≤ n
  split
  · exact bound
  exact start.moves.2 l

theorem shift (saved : Saved C x X σ n 2) (room : Small b 27) (fit : Small b i) :
    Saved C x (advance X i) (Probe.set σ 27 i) n 2 := by
  refine ⟨?_,saved.data,saved.out,?_,?_⟩
  · intro l sl fl h
    by_cases e : l=27
    · subst l;exact set_ok fit
    rw [set_index sl room e,advance_keep _ _ _ e];exact saved.fixed l sl fl h
  · intro l hl t
    rw [set_index (room.down (by omega)) room (by omega)]
    exact saved.low l hl t
  intro l hl ll
  rw [set_index (room.down (by omega)) room (by omega),advance_keep _ _ _ (by omega)]
  exact saved.saved l hl ll

#print axioms advanceBuffer
#print axioms extended
#print axioms lowerDisplay
#print axioms shift
end WordRAM.Native.Consult
