import WordGiftRecord

/-! Exactly one load on sender hit: current-table label IDs need not
be the stable physical metadata addresses of their live axes. -/
namespace WordRAM.Native.Consult.Cross
open Ordinary Probe ParityCode Lean.Grind FieldCPU Threaded Mixed
open ForestLine.Executable WordFredman
open PortChart.Exit.RoundState.Rotor ParityGuard
open StencilRelink (Frame Buffer)
open RollCode (Tape pack)
open PortBill (physical)
open FiveBound (width)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f pc n k D ret top i j hit miss emptyPc m d u A R w addr base : Nat}
  {inp : Input F P} {x : Ctrl F P} {X : Tape F}
  {C : Codec F f} {σ τ : State b f} {H : File b} {weights : Ix b → Word b}
  {S : FiveStore.Store F} {prog : List Code} {a : RollKernel.Recipe .rect (2*k) (4*k+1)}
  {s : Sheet F P} {name : Nat → Nat} {sc : Scalars P} {T : TensorBlocks.Table}
  {h : Enabled T sc inp s} {role : Role} {o vv : Nat → Int}
  {xs : List Cell} {owner : Cell → Nat} {dec : Coord → Option Nat}
  {M : Nat → Int} {V : Store}




open WordRAM.Native.Consult.Alias (AliasHeader readHeader fetchHeader)
open WordBootGate (captureAt ownEnv captured)
open WordBootAuxCPU (atPC)
structure Layout (a : RollKernel.Recipe .rect (2*k) (4*k+1)) (b pc hit miss ret emptyPc : Nat)
    (prog : List Code) : Prop where
  search : Exact.Placed b pc miss hit prog
  refer : Lines b hit [readHeader] prog
  reject : Lines b (hit+1) (gate (hit+1) miss) prog
  copyKey : Lines b (hit+4) pins prog
  order : Lines b (hit+6) (stepTo (hit+6)) prog
  copy : Lines b (hit+17) restore prog
  site : Site prog (StencilRawRead.cmd a.tab) (hit+22) ret
  test : Lines b ret [.ordinary (.iszero (.reg 1) emptyPc)] prog
  low : Small b 26
  fail : Small b emptyPc


theorem attempt (h : Enabled T sc inp s)
    (view : View h role j o vv xs owner dec R w M V (index σ 5) (index σ 6))
    (weights : Ix b → Word b) (L : Layout a b pc hit (emptyPc+5) ret emptyPc prog) (pos : At σ pc addr)
    (saveAgain : Lines b emptyPc save prog)
    (size : xs.length < 2^d)
    (mem : Threaded.Wired σ base m addr (grow d 0 xs)) (z : index σ 2=0)
    (p : Banks H m R w u A M V) (hu : index σ 5<m) (hv : index σ 6<m)
    (saved : Saved C x X σ n 2) (partner : Header b n X s.line name j (index σ 7))
    (headers : ∀ z∈xs, AliasHeader b n X s.line name (owner z) z.1)
    (start : Start prog inp (pack x X (hit+22)) n)
    (space : Small b (n+StencilRawRead.cost a.tab (width inp.n)))
    (buf : Buffer a.tab S (physical inp.n) (width inp.n) D X)
    (model : WordField.Model s.line name top S) (fit : top ≤ physical inp.n)
    (mj : j ∈ s.line.desk.shelf.axes) :
    ∃ τ J Y t, Run C (env C inp weights) prog ⟨σ,H⟩ (.step ⟨τ,J⟩) t ∧
      t ≤ d*Exact.charge R w + 30 + bump a inp ∧
      Banks J m R w u A M V ∧
      Buffer a.tab S (physical inp.n) (width inp.n) D Y ∧ (∀ l≥27, Y.ix l=X.ix l) ∧
      Start prog inp (pack x Y (hit+22)) (n+bump a inp) ∧
      Stay C x Y s j (n+bump a inp) (emptyPc+5) ret τ ∧ J.main .gram=H.main .gram ∧ Roots J s (choose s j) := by
  obtain ⟨ρ,J,t,filtered,bound,keep,panel,notFound,found⟩ :=
    Exact.returned view C (env C inp weights) (fenced L.search) pos size mem z p hu hv
  obtain ⟨run,clean⟩:=Scratch.replay filtered
  have gr : J.main .gram=H.main .gram:=by
    funext a b c;exact clean.bank false .gram a b c (fun q=>by cases q.1 <;> contradiction)
  have safe := saved.kept L.low keep
  cases eq : s.line.desk.sender j with
  | none =>
    have skip : s.line.desk.pick j=none := by simp [Desk.pick,eq]
    refine ⟨ρ,J,X,t,run,by omega,panel,buf,fun _ _ => rfl,more start _,?_⟩
    simp only [Roots,Stay,choose,skip,Option.filter_none]
    exact ⟨⟨notFound eq,safe.relax _⟩,gr,by simp⟩
  | some i =>
    obtain ⟨pcρ,r,mr,addr,own⟩ := found i eq
    have mi := h.reached.authorized.1.state.mounted.st.armed.ready.live.live (view.active _ mr)
    rw [own] at mi
    have head := headers r mr
    rw [addr,own] at head
    have cur : Cursor C x X ρ n (index ρ 4) (index σ 7) :=
      ⟨safe,(keep.cells _ (L.low.down (by decide)) (by decide) (by decide)).trans z,rfl,
       keep.cells _ (L.low.down (by decide)) (by decide) (by decide)⟩
    obtain ⟨μ,readHeaderStep,cur',pμ⟩ := fetchHeader (I:=env C inp weights) (H:=J) L.refer L.low head cur pcρ
    have gateRun := blocked (env C inp weights) J L.reject cur' head.body partner pμ
    have run' := run.append (.one readHeaderStep)
    dsimp only at gateRun
    by_cases e : s.line.desk.s.g.block i=s.line.desk.s.g.block j
    · have skip : s.line.desk.pick j=none := by simp [Desk.pick,eq,e]
      rw [ite_eq_left e] at gateRun
      refine ⟨go μ (emptyPc+5),J,X,_,run'.append gateRun,by omega,panel,buf,
        fun _ _ => rfl,more start _,?_⟩
      simp only [Roots,Stay,choose,skip,Option.filter_none]
      exact ⟨⟨idx_eq L.search.exit,(cur'.jump (emptyPc+5)).keep.relax _⟩,gr,by simp⟩
    have use : s.line.desk.pick j=some (i,j) := by simp [Desk.pick,eq,e]
    rw [ite_eq_right e] at gateRun
    obtain ⟨U,written,active,frame,left,right⟩ := record (s:=s) (env C inp weights) J cur'
      head.body partner L.copyKey panel
    have outFrame:=frame.trans gr
    obtain ⟨ζ,l,order,d₁,y,pζ,ri,rj⟩ := names (I:=env C inp weights) (H:=U)
      L.order L.low (cur'.jump (hit+6)) head.body partner (idx_eq L.copyKey.cap)
    obtain ⟨ξ,reset,pξ,d₂,e₁,e₂⟩ := back (I:=env C inp weights) (H:=U) L.copy L.low y pζ
    obtain ⟨Y,g,d₃,v,held,st,out,read⟩ := extended sc U weights d₂ L.low pξ start space buf
      L.site L.test model fit mi mj (e₁.trans ri) (e₂.trans rj)
    have part := ((((run'.append gateRun).append written).append order).append reset).append read
    have showState := lowerDisplay (dest:=exitPC s.line i j ret emptyPc) C st space
    by_cases nz : s.line.desk.test (i,j)=true
    · refine ⟨_,U,Y,_,part,?_,active,v,held,st,?_⟩
      · unfold bump;omega
      simp only [Stay,choose,use,Option.filter_some,nz,ite_true]
      have eqPC : Small b (ret+1) := L.test.cap
      refine ⟨⟨?_,showState⟩,outFrame,?_⟩
      · change (idx b (exitPC s.line i j ret emptyPc)).val=ret+1
        rw [exitPC,ite_eq_left nz,idx_eq eqPC]
      intro k q e;cases e;exact ⟨left,right⟩
    have atPC : (lower b C (pack x Y (exitPC s.line i j ret emptyPc))).pc.val=emptyPc := by
      change (idx b (exitPC s.line i j ret emptyPc)).val=_
      rw [exitPC,ite_eq_right nz,idx_eq L.fail]
    obtain ⟨τ,r₅,endPC,saf,_⟩ := stash (I:=env C inp weights) (H:=U) saveAgain L.low showState atPC
    refine ⟨τ,U,Y,_,part.append r₅,?_,active,v,held,st,?_⟩
    · unfold bump;omega
    simp only [Stay,choose,use,Option.filter_some,ite_eq_right nz]
    exact ⟨⟨endPC,saf⟩,outFrame,fun _ _ h=>nomatch h⟩



#print axioms attempt
end WordRAM.Native.Consult.Cross
