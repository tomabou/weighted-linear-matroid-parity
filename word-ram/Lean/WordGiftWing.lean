import WordGiftReady
import WordClockStable
namespace WordRAM.Native.Consult.Track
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


namespace Live
variable {m₀ K price : Nat} {L₀ R₀ : Nat→Nat}

structure Panel (H : File b) (V : Store) (M : Nat→Int)
    (m₀ R w K : Nat) (L₀ R₀ : Nat→Nat) (m : Nat) : Prop where
  tags : Virtual.StateOf H V M m₀ R w K L₀ R₀ m
  max : Small b (8*K)
  room : Room b 8 1 16 w

theorem Panel.save (p : Panel H V M m₀ R w K L₀ R₀ m) (r : Reg) (i : Nat)
    (rb : r≠.blocks) (rw : r≠.width) :
    Panel (WordBootGate.save H r i) V M m₀ R w K L₀ R₀ m:=by
  have z:=p.tags.store
  refine ⟨⟨⟨?_,?_,z.aux,z.main,z.norm,z.size⟩,p.tags.tags,p.tags.aux⟩,p.max,p.room⟩
  · simpa [atReg,WordBootGate.save,bind,Ne.symm rb] using z.br
  simpa [atReg,WordBootGate.save,bind,Ne.symm rw] using z.bw

theorem record (I : InputROM b f) (H : File b)
    (cur : Cursor C x X σ n base addr)
    (a₁ : Header b n X s.line name i base) (a₂ : Header b n X s.line name j addr)
    (site : Lines b pc pins prog) (p : Panel H V M m₀ R w K L₀ R₀ m) :
    ∃G,Run C I prog (atPC σ H pc) (.step (atPC σ G (pc+4))) 12 ∧
      Panel G V M m₀ R w K L₀ R₀ m ∧ G.main .gram=H.main .gram ∧
      atReg G.env .inner (s.line.desk.s.g.block i) ∧ atReg G.env .outer (s.line.desk.s.g.block j) ∧ Pointers G s name i j X n:=by
  have x₁:= (cur.read (z:=base) (.inl rfl) rfl a₁.base (a₁.cap.down (by omega))).trans a₁.block
  have x₂:= (cur.read (z:=addr) (.inr rfl) rfl a₂.base (a₂.cap.down (by omega))).trans a₂.block
  have cap : Small b (pc+4):=site.cap
  let B:=WordBootGate.save H .inner (labelAt σ (.ptr 4))
  let G:=WordBootGate.save B .outer (labelAt σ (.ptr 7))
  have t₁:=captureAt (C:=C) (I:=I) (σ:=σ) (H:=H) (dst:=.inner) (a:=.ptr 4)
    (cap.down (show pc≤pc+4 by omega)) (site.line 0 (by decide))
  have t₂:=captureAt (C:=C) (I:=I) (σ:=σ) (H:=B) (dst:=.outer) (a:=.ptr 7)
    (cap.down (show pc+1≤pc+4 by omega)) (site.line 1 (by decide))
  let Z:=WordBootGate.save G .seen (labelAt σ (.reg 4))
  let W:=WordBootGate.save Z .dig (labelAt σ (.reg 7))
  have t₃:=captureAt (C:=C) (I:=I) (σ:=σ) (H:=G) (dst:=.seen) (a:=.reg 4)
    (cap.down (show pc+2≤pc+4 by omega)) (site.line 2 (by decide))
  have t₄:=captureAt (C:=C) (I:=I) (σ:=σ) (H:=Z) (dst:=.dig) (a:=.reg 7)
    (cap.down (show pc+3≤pc+4 by omega)) (site.line 3 (by decide))
  refine ⟨W,.more t₁ (.more t₂ (.more t₃ (.one t₄))),
    ((((p.save .inner _ (by decide) (by decide)).save .outer _ (by decide) (by decide)).save .seen _ (by decide) (by decide)).save .dig _ (by decide) (by decide)),rfl,?_,?_,?_⟩
  · rw [←x₁];exact ownEnv H .inner (captured σ (.ptr 4))
  · rw [←x₂];exact ownEnv B .outer (captured σ (.ptr 7))
  refine ⟨base,addr,?_,?_,a₁,a₂⟩
  · rw [←cur.left];exact ownEnv G .seen (captured σ (.reg 4))
  rw [←cur.right];exact ownEnv Z .dig (captured σ (.reg 7))



theorem direct {I : InputROM b f}
    (cursor : Cursor C x X σ n (base+2) (addr+2))
    (a₁ : Header b n X s.line name i base) (a₂ : Header b n X s.line name j addr)
    (site : Lines b pc readNames prog) (p : Panel H V M m₀ R w K L₀ R₀ m)
    (pos : σ.pc.val=pc) :
    Run C I prog ⟨σ,H⟩ (.step (atPC σ (current H σ) (pc+2))) 6 ∧
    Panel (current H σ) V M m₀ R w K L₀ R₀ m ∧
    atReg (current H σ).env .ti (name i) ∧ atReg (current H σ).env .tj (name j):=by
  have cap : Small b (pc+2):=site.cap
  let B:=WordBootGate.save H .ti (labelAt σ (.ptr 4))
  have t₁:=captureAt (C:=C) (I:=I) (σ:=σ) (H:=H) (dst:=.ti) (a:=.ptr 4)
    (cap.down (show pc≤pc+2 by omega)) (site.line 0 (by decide))
  have t₂:=captureAt (C:=C) (I:=I) (σ:=σ) (H:=B) (dst:=.tj) (a:=.ptr 7)
    (cap.down (show pc+1≤pc+2 by omega)) (site.line 1 (by decide))
  have eq : atPC σ H pc=⟨σ,H⟩:=by
    rw [←pos];simp only [atPC,Ordinary.go,show idx b σ.pc.val=σ.pc from Fin.ext (idx_eq σ.pc.isLt)]
  have l : labelAt σ (.ptr 4)=name i:=
    (cursor.read (z:=base+2) (.inl rfl) rfl (by have:=a₁.base;omega) a₁.cap).trans a₁.label
  have r : labelAt σ (.ptr 7)=name j:=
    (cursor.read (z:=addr+2) (.inr rfl) rfl (by have:=a₂.base;omega) a₂.cap).trans a₂.label
  rw [eq] at t₁
  exact ⟨.more t₁ (.one t₂),((p.save .ti _ (by decide) (by decide)).save .tj _ (by decide) (by decide)),
    (ownEnv H .ti (captured σ (.ptr 4))).trans (congrArg Nat.cast l),
    (ownEnv B .tj (captured σ (.ptr 7))).trans (congrArg Nat.cast r)⟩


structure Wing (a : RollKernel.Recipe .rect (2*k) (4*k+1)) (b hit miss ret emptyPc : Nat)
    (prog : List Code) : Prop where
  exit : Small b miss
  refer : Lines b hit [readHeader] prog
  reject : Lines b (hit+1) (gate (hit+1) miss) prog
  copyKey : Lines b (hit+4) pins prog
  order : Lines b (hit+8) (stepTo (hit+8)) prog
  literal : Lines b (hit+19) readNames prog
  copy : Lines b (hit+21) restore prog
  site : Site prog (StencilRawRead.cmd a.tab) (hit+26) ret
  test : Lines b ret [.ordinary (.iszero (.reg 1) emptyPc)] prog
  low : Small b 26
  fail : Small b emptyPc


theorem attempt (h : Enabled T sc inp s)
    (active : ∀a∈xs,s.line.desk.s.g.role (owner a)=.plus)
    (weights : Ix b → Word b) (L : Wing a b hit (emptyPc+5) ret emptyPc prog)
    (saveAgain : Lines b emptyPc save prog)
    (z : index σ 2=0) (p : Panel H V M m₀ R w K L₀ R₀ m)
    (read : ∃ ρ J t,Run C (env C inp weights) prog ⟨σ,H⟩ (.step ⟨ρ,J⟩) t ∧ t≤d*price+1 ∧
      Keep σ ρ ∧ Scratch.Clean H J ∧ (s.line.desk.sender j=none → ρ.pc.val=emptyPc+5) ∧
      (∀i,s.line.desk.sender j=some i→ρ.pc.val=hit ∧ ∃a∈xs,a.1=index ρ 4 ∧ owner a=i))
    (saved : Saved C x X σ n 2) (partner : Header b n X s.line name j (index σ 7))
    (headers : ∀ z∈xs, AliasHeader b n X s.line name (owner z) z.1)
    (start : Start prog inp (pack x X (hit+26)) n)
    (space : Small b (n+StencilRawRead.cost a.tab (width inp.n)))
    (buf : Buffer a.tab S (physical inp.n) (width inp.n) D X)
    (model : WordField.Model s.line name top S) (fit : top ≤ physical inp.n)
    (mj : j ∈ s.line.desk.shelf.axes) :
    ∃ τ J Y t, Run C (env C inp weights) prog ⟨σ,H⟩ (.step ⟨τ,J⟩) t ∧
      t ≤ d*price + 42 + bump a inp ∧
      Panel J V M m₀ R w K L₀ R₀ m ∧
      Buffer a.tab S (physical inp.n) (width inp.n) D Y ∧ (∀ l≥27, Y.ix l=X.ix l) ∧
      Start prog inp (pack x Y (hit+26)) (n+bump a inp) ∧
      Stay C x Y s j (n+bump a inp) (emptyPc+5) ret τ ∧ J.main .gram=H.main .gram ∧ Roots J s name Y (n+bump a inp) (choose s j) := by
  obtain ⟨ρ,J,t,run,bound,keep,clean,notFound,found⟩:=read
  have panel : Panel J V M m₀ R w K L₀ R₀ m:=
    ⟨clean.stateOf p.tags (L.low.down (by decide)),p.max,p.room⟩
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
    have mi := h.reached.authorized.1.state.mounted.st.armed.ready.live.live (active _ mr)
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
      exact ⟨⟨idx_eq L.exit,(cur'.jump (emptyPc+5)).keep.relax _⟩,gr,by simp⟩
    have use : s.line.desk.pick j=some (i,j) := by simp [Desk.pick,eq,e]
    rw [ite_eq_right e] at gateRun
    obtain ⟨U,written,active₀,frame,left,right,loc⟩ := record (s:=s) (env C inp weights) J cur'
      head.body partner L.copyKey panel
    have outFrame:=frame.trans gr
    obtain ⟨ζ,l,order,d₁,y,cur₁,pζ,ri,rj⟩ := names2 (I:=env C inp weights) (H:=U)
      L.order L.low (cur'.jump (hit+8)) head.body partner (idx_eq L.copyKey.cap)
    obtain ⟨directRun,active,na,nb⟩:=direct (s:=s) (I:=env C inp weights) cur₁ head.body partner L.literal active₀ pζ
    let U' := current U ζ
    obtain ⟨ξ,reset,pξ,d₂,e₁,e₂⟩ := back (I:=env C inp weights) (H:=U') L.copy L.low
      (cur₁.jump (hit+21)).keep (idx_eq L.literal.cap)
    obtain ⟨Y,g,d₃,v,held,st,out,read⟩ := extended sc U' weights d₂ L.low pξ start space buf
      L.site L.test model fit mi mj (e₁.trans ri) (e₂.trans rj)
    have part := (((((run'.append gateRun).append written).append order).append directRun).append reset).append read
    have showState := lowerDisplay (dest:=exitPC s.line i j ret emptyPc) C st space
    by_cases nz : s.line.desk.test (i,j)=true
    · refine ⟨_,U',Y,_,part,?_,active,v,held,st,?_⟩
      · unfold bump;omega
      simp only [Stay,choose,use,Option.filter_some,nz,ite_true]
      have eqPC : Small b (ret+1) := L.test.cap
      refine ⟨⟨?_,showState⟩,outFrame,?_⟩
      · change (idx b (exitPC s.line i j ret emptyPc)).val=ret+1
        rw [exitPC,ite_eq_left nz,idx_eq eqPC]
      intro k q e;cases e;exact ⟨left,right,loc.grow (Nat.le_add_right ..) held,na,nb⟩
    have atPC : (lower b C (pack x Y (exitPC s.line i j ret emptyPc))).pc.val=emptyPc := by
      change (idx b (exitPC s.line i j ret emptyPc)).val=_
      rw [exitPC,ite_eq_right nz,idx_eq L.fail]
    obtain ⟨τ,r₅,endPC,saf,_⟩ := stash (I:=env C inp weights) (H:=U') saveAgain L.low showState atPC
    refine ⟨τ,U',Y,_,part.append r₅,?_,active,v,held,st,?_⟩
    · unfold bump;omega
    simp only [Stay,choose,use,Option.filter_some,ite_eq_right nz]
    exact ⟨⟨endPC,saf⟩,outFrame,fun _ _ h=>nomatch h⟩


#print axioms attempt
end Live
end WordRAM.Native.Consult.Track
