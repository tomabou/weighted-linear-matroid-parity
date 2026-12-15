import WordThreadExact
import WordCPUFork
import WordFieldSession
import WordField

/-! Bridge the lookup register ABI back to a FiveStore query. Only the
low scratch registers are forgotten. All aligned field data, ownership
banks, workspace pointer and the caller frame are recovered and checked.
The field test uses the actual oriented entry returned by nativeRead. -/
namespace WordRAM.Native.Consult
open Ordinary Probe ParityCode Lean.Grind FieldCPU
open ForestLine.Executable
open StencilRelink (Frame Buffer)
open StencilQuiet (Hold Fixed)
open RollCode (Tape pack)
open PortBill (physical)
open FiveBound (width)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {b f pc n k D ret top i j : Nat} {u : Input F P} {x : Ctrl F P} {X : Tape F}
  {C : Codec F f} {σ τ : State b f} {H : File b} {weights : Ix b → Word b}
  {S : FiveStore.Store F} {prog : List Code} {a : RollKernel.Recipe .rect (2*k) (4*k+1)}
  {s : Frontline F P} {name : Nat → Nat}

/-- Physical caller footprint. Clock and tree scratch in registers 2..6
must be restored *before* this predicate can be used. -/
structure Display (C : Codec F f) (x : Ctrl F P) (X : Tape F) (σ : State b f) (n : Nat) : Prop where
  fixed : ∀ i, Small b i → Fixed i → index σ i = X.ix i
  data : σ.data = fun a => C.enc (X.mem a.val)
  out : σ.out = x.result.map (row b)
  low : ∀ i < 27, index σ i ≤ n

def reload (X : Tape F) (σ : State b f) : Tape F :=
  {X with ix := fun i => if i < 27 then index σ i else X.ix i}

theorem reloaded (d : Display C x X σ n) (small : Small b 26) (pos : σ.pc.val=pc)
    (start : Start prog u (pack x X pc) n)
    (buf : Buffer a.tab S (physical u.n) (width u.n) D X) :
    let Y := reload X σ
    lower b C (pack x Y pc) = σ ∧ Start prog u (pack x Y pc) n ∧
    Buffer a.tab S (physical u.n) (width u.n) D Y ∧ Frame a.tab (physical u.n) D X Y := by
  let Y := reload X σ
  have h : Hold X Y := by
    refine ⟨?_,fun _ _ _ => rfl⟩
    intro i q
    unfold Y reload
    dsimp only
    split
    · exact d.fixed _ (small.down (by omega)) q
    rfl
  have eq : lower b C (pack x Y pc)=σ := by
    have e : (fun i : Ix b => idx b (Y.ix i.val)) = σ.ix := by
      funext i
      have v : Y.ix i.val = index σ i.val := by
        unfold Y reload
        dsimp only
        split
        · rfl
        exact (d.fixed _ i.isLt (by unfold Fixed;omega)).symm
      have canon : idx b i.val=i := Fin.ext (idx_eq i.isLt)
      rw [v,index,canon]
      exact Fin.ext (idx_eq (σ.ix i).isLt)
    unfold lower pack
    dsimp only
    have ym : Y.mem = X.mem := rfl
    rw [e,ym,←d.data,←d.out,←pos]
    have pcOK : idx b σ.pc.val=σ.pc := Fin.ext (idx_eq σ.pc.isLt)
    rw [pcOK]
  refine ⟨eq,⟨⟨start.moves.1,?_⟩,start.prog,start.rows,start.pairs,start.columns⟩,
    ⟨h.live buf.live,h.indexed buf.live buf.directory,?_,buf.small⟩,
    StencilRelink.old (StencilDetach.unchanged buf.live h) buf.ptr⟩
  · intro i
    change Y.ix i≤n
    unfold Y reload
    dsimp only
    split
    · exact d.low i (by assumption)
    exact start.moves.2 i
  have := StencilQuiet.low a.tab
  rw [h.fixed _ (by unfold Fixed;omega)]
  exact buf.ptr

def first (s : Frontline F P) (name : Nat → Nat) (i j : Nat) :=
  if i ∈ s.desk.shelf.rows then name i else name j

def second (s : Frontline F P) (name : Nat → Nat) (i j : Nat) :=
  if i ∈ s.desk.shelf.rows then name j else name i

theorem orientedCell (model : WordField.Model s name top S) (fit : top ≤ physical u.n)
    (mi : i ∈ s.desk.shelf.axes) (mj : j ∈ s.desk.shelf.axes) :
    first s name i j < physical u.n ∧ second s name i j < physical u.n ∧
    FiveStore.eval S (first s name i j) (second s name i j) = oriented s.desk (i,j) := by
  have ri := Nat.lt_of_lt_of_le (model.lt _ mi) fit
  have rj := Nat.lt_of_lt_of_le (model.lt _ mj) fit
  unfold first second oriented
  dsimp only
  split
  · exact ⟨ri,rj,(model.eq i mi j mj).symm⟩
  exact ⟨rj,ri,(model.eq j mj i mi).symm⟩


def exitPC (s : Frontline F P) (i j ret miss : Nat) :=
  if s.desk.test (i,j) then ret+1 else miss

variable {miss : Nat}

theorem testCell (Y : Tape F) (small : Small b 26)
    (atRet : Lines b ret [.ordinary (.iszero (.reg 1) miss)] prog)
    (cell : Y.mem 1 = oriented s.desk (i,j)) :
    Tick C (env C u weights) prog (state C H (pack x Y ret))
      (.step (state C H (pack x Y (exitPC s i j ret miss)))) 1 := by
  have sr : Small b ret := atRet.cap.down (Nat.le_add_right _ _)
  refine Lines.issue (σ := lower b C (pack x Y ret)) (i:=0) atRet (by simp)
    (idx_eq sr) (op:=.iszero (.reg 1) miss) rfl ?_
  simp only [dispatch,socket,lower,pack,idx_eq sr,
    idx_eq (small.down (show 1≤26 by decide)),C.ok,cell,exitPC,test,Ordinary.next,go]
  by_cases z : oriented s.desk (i,j)=0
  · simp [z]
  simp [z]

theorem consult (sc : Scalars P) (H : File b) (weights : Ix b → Word b)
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
      Buffer a.tab S (physical u.n) (width u.n) D Y ∧ Frame a.tab (physical u.n) D X Y ∧
      Y.mem 1 = oriented s.desk (i,j) ∧
      Run C (env C u weights) prog ⟨σ,H⟩
        (.step (state C H (pack x Y (exitPC s i j ret miss)))) t := by
  obtain ⟨front,back,rfl,rfl⟩ := site
  obtain ⟨eq,pre,v,fm⟩ := reloaded d small pos start buf
  obtain ⟨hi,hj,cell⟩ := orientedCell model fit mi mj
  have r : (reload X σ).ix 20=first s name i j := rowName
  have c : (reload X σ).ix 21=second s name i j := colName
  rw [←r] at hi cell
  rw [←c] at hj cell
  obtain ⟨Y,t,bound,ok,frame,read,run⟩ := nativeRead sc C H weights v hi hj pre space
  have testRun := testCell (C:=C) (x:=x) (u:=u) (weights:=weights) (H:=H)
    Y small atRet (read.trans cell)
  have init : state C H (pack x (reload X σ) front.length) = ⟨σ,H⟩ := by
    unfold state;rw [eq]
  rw [init] at run
  exact ⟨Y,t+1,by omega,ok,fm.trans frame,read.trans cell,run.append (.one testRun)⟩

#print axioms consult
end WordRAM.Native.Consult
