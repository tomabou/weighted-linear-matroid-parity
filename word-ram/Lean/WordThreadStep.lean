import WordThreadPick
import WordThreadHold

/-! A checked, repeatable candidate step. On a rejected zero we
automatically save the field registers again at the post-call PC.
Both forms of rejection return to the same PC with the same invariant. -/

namespace WordRAM.Native.Consult
open Ordinary Probe ParityCode Lean.Grind FieldCPU Threaded Mixed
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


def bump (a : RollKernel.Recipe .rect (2*k) (4*k+1)) (inp : Input F P) :=
  StencilRawRead.cost a.tab (width inp.n)

def choose (s : Sheet F P) (j : Nat) :=
  (s.line.desk.pick j).filter s.line.desk.test

def Stay (C : Codec F f) (x : Ctrl F P) (Y : Tape F)
    (s : Sheet F P) (j n miss ret : Nat) (τ : State b f) :=
  match choose s j with
  | none => τ.pc.val=miss ∧ Saved C x Y τ n 2
  | some _ => τ.pc.val=ret+1 ∧ Display C x Y τ n

theorem Saved.relax (p : Saved C x X σ n 2) (i : Nat) : Saved C x X σ (n+i) 2 :=
  ⟨p.fixed,p.data,p.out,fun l h e => Nat.le_trans (p.low l h e) (Nat.le_add_right ..),p.saved⟩

theorem more (start : Start prog inp (pack x X pc) n) (i : Nat) :
    Start prog inp (pack x X pc) (n+i) :=
  ⟨⟨Nat.le_trans start.moves.1 (Nat.le_add_right ..),
    fun l => Nat.le_trans (start.moves.2 l) (Nat.le_add_right ..)⟩,
    Nat.le_trans start.prog (Nat.le_add_right ..),Nat.le_trans start.rows (Nat.le_add_right ..),
    Nat.le_trans start.pairs (Nat.le_add_right ..),Nat.le_trans start.columns (Nat.le_add_right ..)⟩

theorem attempt (h : Enabled T sc inp s)
    (view : View h role j o vv xs owner dec R w M V (index σ 5) (index σ 6))
    (weights : Ix b → Word b) (L : Layout a b pc hit (emptyPc+5) ret emptyPc prog) (pos : At σ pc addr)
    (saveAgain : Lines b emptyPc save prog)
    (size : xs.length < 2^d)
    (mem : Threaded.Wired σ base m addr (grow d 0 xs)) (z : index σ 2=0)
    (p : Banks H m R w u A M V) (hu : index σ 5<m) (hv : index σ 6<m)
    (saved : Saved C x X σ n 2) (partner : Header b n X s.line name j (index σ 7))
    (headers : ∀ z∈xs, Header b n X s.line name (owner z) z.1)
    (start : Start prog inp (pack x X (hit+19)) n)
    (space : Small b (n+StencilRawRead.cost a.tab (width inp.n)))
    (buf : Buffer a.tab S (physical inp.n) (width inp.n) D X)
    (model : WordField.Model s.line name top S) (fit : top ≤ physical inp.n)
    (mj : j ∈ s.line.desk.shelf.axes) :
    ∃ τ J Y t, Run C (env C inp weights) prog ⟨σ,H⟩ (.step ⟨τ,J⟩) t ∧
      t ≤ d*Exact.charge R w + 23 + bump a inp ∧
      Banks J m R w u A M V ∧
      Buffer a.tab S (physical inp.n) (width inp.n) D Y ∧ (∀ l≥27, Y.ix l=X.ix l) ∧
      Start prog inp (pack x Y (hit+19)) (n+bump a inp) ∧
      Stay C x Y s j (n+bump a inp) (emptyPc+5) ret τ := by
  obtain ⟨ρ,J,t,run,bound,keep,panel,notFound,found⟩ :=
    Exact.returned view C (env C inp weights) L.search pos size mem z p hu hv
  have safe := saved.kept L.low keep
  cases eq : s.line.desk.sender j with
  | none =>
    have skip : s.line.desk.pick j=none := by simp [Desk.pick,eq]
    refine ⟨ρ,J,X,t,run,by omega,panel,buf,fun _ _ => rfl,more start _,?_⟩
    simp only [Stay,choose,skip,Option.filter_none]
    exact ⟨notFound eq,safe.relax _⟩
  | some i =>
    obtain ⟨pcρ,r,mr,addr,own⟩ := found i eq
    have mi := h.reached.authorized.1.state.mounted.st.armed.ready.live.live (view.active _ mr)
    rw [own] at mi
    have head := headers r mr
    rw [addr,own] at head
    have cur : Cursor C x X ρ n (index ρ 4) (index σ 7) :=
      ⟨safe,(keep.cells _ (L.low.down (by decide)) (by decide) (by decide)).trans z,rfl,
       keep.cells _ (L.low.down (by decide)) (by decide) (by decide)⟩
    have gateRun := blocked (env C inp weights) J L.reject cur head partner pcρ
    dsimp only at gateRun
    by_cases e : s.line.desk.s.g.block i=s.line.desk.s.g.block j
    · have skip : s.line.desk.pick j=none := by simp [Desk.pick,eq,e]
      rw [ite_eq_left e] at gateRun
      refine ⟨go ρ (emptyPc+5),J,X,t+2,run.append gateRun,by omega,panel,buf,
        fun _ _ => rfl,more start _,?_⟩
      simp only [Stay,choose,skip,Option.filter_none]
      exact ⟨idx_eq L.search.exit,(cur.jump (emptyPc+5)).keep.relax _⟩
    have use : s.line.desk.pick j=some (i,j) := by simp [Desk.pick,eq,e]
    rw [ite_eq_right e] at gateRun
    obtain ⟨ζ,l,order,d₁,y,pζ,ri,rj⟩ := names (I:=env C inp weights) (H:=J)
      L.order L.low (cur.jump (hit+3)) head partner (idx_eq L.reject.cap)
    obtain ⟨ξ,reset,pξ,d₂,e₁,e₂⟩ := back (I:=env C inp weights) (H:=J) L.copy L.low y pζ
    obtain ⟨Y,g,d₃,v,held,st,out,read⟩ := extended sc J weights d₂ L.low pξ start space buf
      L.site L.test model fit mi mj (e₁.trans ri) (e₂.trans rj)
    have part := (((run.append gateRun).append order).append reset).append read
    have showState := lowerDisplay (dest:=exitPC s.line i j ret emptyPc) C st space
    by_cases nz : s.line.desk.test (i,j)=true
    · refine ⟨_,J,Y,_,part,?_,panel,v,held,st,?_⟩
      · unfold bump;omega
      simp only [Stay,choose,use,Option.filter_some,nz,ite_true]
      have eqPC : Small b (ret+1) := L.test.cap
      refine ⟨?_,showState⟩
      change (idx b (exitPC s.line i j ret emptyPc)).val=ret+1
      rw [exitPC,ite_eq_left nz,idx_eq eqPC]
    have atPC : (lower b C (pack x Y (exitPC s.line i j ret emptyPc))).pc.val=emptyPc := by
      change (idx b (exitPC s.line i j ret emptyPc)).val=_
      rw [exitPC,ite_eq_right nz,idx_eq L.fail]
    obtain ⟨τ,r₅,endPC,saf,_⟩ := stash (I:=env C inp weights) (H:=J) saveAgain L.low showState atPC
    refine ⟨τ,J,Y,_,part.append r₅,?_,panel,v,held,st,?_⟩
    · unfold bump;omega
    simp only [Stay,choose,use,Option.filter_some,ite_eq_right nz]
    exact ⟨endPC,saf⟩

#print axioms attempt
end WordRAM.Native.Consult
