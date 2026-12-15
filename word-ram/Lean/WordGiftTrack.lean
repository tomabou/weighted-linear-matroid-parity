import WordGiftClassify


/-! Block rejection and actual physical row/column routing for a successful
search. A three-word header at each live label contains its block,
row marker and current FiveStore allocation. No pair-specific materialization. -/
namespace WordRAM.Native.Consult.Track
open Ordinary Probe ParityCode Lean.Grind Threaded ForestLine.Executable
open StencilQuiet (Fixed)
open RollCode (Tape pack)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F]
  {b f pc n t i j u v miss z p q : Nat} {C : Codec F f} {x : Ctrl F P} {X : Tape F}
  {σ τ : State b f} {H : File b} {prog text : List Code} {I : InputROM b f}
  {s : Frontline F P} {name : Nat → Nat}

theorem commit2 (L : Lines b pc (stepTo pc) prog) (small : Small b 26)
    (a : Cursor C x X σ n u v) (pos : σ.pc.val=pc+t) (lt : t+1<11)
    (op : (stepTo pc).getD t (.ordinary .abort) = .ordinary (.mov (.reg 20) (.ptr p)))
    (op' : (stepTo pc).getD (t+1) (.ordinary .abort) = .ordinary (.mov (.reg 21) (.ptr q)))
    (qok : q=4 ∨ q=7)
    (target : 27 ≤ if q=4 then u else v)
    (fits : Small b (if q=4 then u else v))
    (e₁ : labelAt σ (.ptr p)=i) (e₂ : labelAt σ (.ptr q)=j) (hi : i≤n) (hj : j≤n) :
    ∃ τ, Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) 2 ∧ Saved C x X τ n 2 ∧ Cursor C x X τ n u v ∧ τ.pc.val=pc+(t+2) ∧
      index τ 20=i ∧ index τ 21=j := by
  have room : Small b (pc+11) := L.cap
  have si : Small b i := by rw [←e₁];exact (σ.ix _).isLt
  have sj : Small b j := by rw [←e₂];exact (σ.ix _).isLt
  let ρ := Probe.set σ 20 i
  have t₁ : Tick C I prog ⟨σ,H⟩ (.step ⟨ρ,H⟩) 1 := by
    refine L.issue (show t<11 by omega) pos op ?_
    change Next.step (Probe.set σ 20 (labelAt σ (.ptr p)))=_
    rw [e₁]
  have p₁ : ρ.pc.val=pc+(t+1) := by rw [←Nat.add_assoc];exact setpc pos (room.down (by omega))
  have k : Cursor C x X ρ n u v :=
    ⟨a.keep.scratch small (by decide) (fun _ => hi),
     (set_index (small.down (by omega)) (small.down (by omega)) (by omega)).trans a.zero,
     (set_index (small.down (by omega)) (small.down (by omega)) (by omega)).trans a.left,
     (set_index (small.down (by omega)) (small.down (by omega)) (by omega)).trans a.right⟩
  have qr : labelAt ρ (.ptr q)=j :=
    ((k.read qok rfl target fits).trans (a.read qok rfl target fits).symm).trans e₂
  refine ⟨Probe.set ρ 21 j,.more t₁ (.one (L.issue lt p₁ op' ?_)),
    k.keep.scratch small (by decide) (fun _ => hj),
    ⟨k.keep.scratch small (by decide) (fun _ => hj),
     (set_index (small.down (by omega)) (small.down (by omega)) (by omega)).trans k.zero,
     (set_index (small.down (by omega)) (small.down (by omega)) (by omega)).trans k.left,
     (set_index (small.down (by omega)) (small.down (by omega)) (by omega)).trans k.right⟩,
    ?_,?_,set_ok sj⟩
  · change Next.step (Probe.set ρ 21 (labelAt ρ (.ptr q)))=_
    rw [qr]
  · exact (setpc p₁ (room.down (by omega))).trans (Nat.add_assoc pc (t+1) 1)
  rw [set_index (small.down (by omega)) (small.down (by omega)) (by omega)]
  exact set_ok si

theorem names2 (L : Lines b pc (stepTo pc) prog) (small : Small b 26)
    (a : Cursor C x X σ n u v) (a₁ : Header b n X s name i u) (a₂ : Header b n X s name j v)
    (pos : σ.pc.val=pc) :
    ∃ τ k, Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) k ∧ k≤8 ∧ Saved C x X τ n 2 ∧ Cursor C x X τ n (u+2) (v+2) ∧ τ.pc.val=pc+11 ∧
      index τ 20=first s name i j ∧ index τ 21=second s name i j := by
  have room : Small b (pc+11) := L.cap
  have ub := a₁.base
  have vb := a₂.base
  have vl := a₂.endAt
  obtain ⟨_,t₀,c₁,p₁⟩ := incLeft (H:=H) (I:=I) (t:=0) L small a pos
    (a₁.cap.down (by omega)) (by decide) rfl
  obtain ⟨_,t₁,c₂,p₂⟩ := incRight (H:=H) (I:=I) (t:=1) L small c₁ p₁
    (a₂.cap.down (by omega)) (by omega) (by decide) rfl
  obtain ⟨ρ,t₂,c₃,p₃⟩ := incRight (H:=H) (I:=I) (t:=2) L small c₂ p₂
    a₂.cap vl (by decide) rfl
  have sign : labelAt ρ (.ptr 4) ≤ index ρ 2 ↔ i∈s.desk.shelf.rows := by
    rw [c₃.read (z:=u+1) (.inl rfl) rfl (by omega) (a₁.cap.down (by omega)),
      c₃.zero,Nat.le_zero,a₁.row]
  have t₃ : Tick C I prog ⟨ρ,H⟩
      (.step ⟨if i∈s.desk.shelf.rows then go ρ (pc+8) else next ρ,H⟩) 1 := by
    refine L.issue (i:=3) (show 3<11 by decide) p₃
      (op:=.le (.ptr 4) (.reg 2) (pc+8)) rfl ?_
    change Next.step (if labelAt ρ (.ptr 4)≤index ρ 2 then _ else _) = _
    simp only [sign]
  unfold first second
  by_cases e : i∈s.desk.shelf.rows
  · rw [ite_eq_left e] at t₃
    rw [ite_eq_left e,ite_eq_left e]
    obtain ⟨ζ,t₄,c₅,p₅⟩ := incLeft (H:=H) (I:=I) (t:=8) L small (c₃.jump (pc+8))
      (idx_eq (room.down (by omega))) a₁.cap (by decide) rfl
    obtain ⟨τ,run,d,d₁,pτ,iu,jv⟩ := commit2 (H:=H) (I:=I) (t:=9) (p:=4) (q:=7)
      L small c₅ p₅ (by decide) rfl rfl (.inr rfl)
      (show 27≤v+2 by omega) a₂.cap
      ((c₅.read (z:=u+2) (.inl rfl) rfl (by omega) a₁.cap).trans a₁.label)
      ((c₅.read (z:=v+2) (.inr rfl) rfl (by omega) a₂.cap).trans a₂.label) a₁.limit a₂.limit
    exact ⟨τ,7,.more t₀ (.more t₁ (.more t₂ (.more t₃ (.more t₄ run)))),by decide,d,d₁,pτ,iu,jv⟩
  rw [ite_eq_right e] at t₃
  rw [ite_eq_right e,ite_eq_right e]
  have c₄ : Cursor C x X (next ρ) n (u+1) (v+2) := c₃.jump (ρ.pc.val+1)
  obtain ⟨ζ,t₄,c₅,p₅⟩ := incLeft (H:=H) (I:=I) (t:=4) L small c₄
    (nextpc p₃ (room.down (by omega))) a₁.cap (by decide) rfl
  obtain ⟨τ,run,d,d₁,pτ,iu,jv⟩ := commit2 (H:=H) (I:=I) (t:=5) (p:=7) (q:=4)
    L small c₅ p₅ (by decide) rfl rfl (.inl rfl)
    (show 27≤u+2 by omega) a₁.cap
    ((c₅.read (z:=v+2) (.inr rfl) rfl (by omega) a₂.cap).trans a₂.label)
    ((c₅.read (z:=u+2) (.inl rfl) rfl (by omega) a₁.cap).trans a₁.label) a₂.limit a₁.limit
  have t₇ : Tick C I prog ⟨τ,H⟩ (.step ⟨go τ (pc+11),H⟩) 1 :=
    L.issue (i:=7) (show 7<11 by decide) pτ (op:=.jump (pc+11)) rfl rfl
  exact ⟨go τ (pc+11),8,.more t₀ (.more t₁ (.more t₂ (.more t₃ (.more t₄
      (run.append (.one t₇)))))),by decide,⟨d.fixed,d.data,d.out,d.low,d.saved⟩,d₁.jump _,idx_eq room,iu,jv⟩
end WordRAM.Native.Consult.Track



/-! Exactly one load on sender hit: current-table label IDs need not
be the stable physical metadata addresses of their live axes. -/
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

def pins : List Code:=[.capture .inner (.ptr 4),.capture .outer (.ptr 7),
  .capture .seen (.reg 4),.capture .dig (.reg 7)]

def Pointers (H : File b) (s : Sheet F P) (name : Nat→Nat) (i j : Nat) (X : Tape F) (n : Nat) :=
  ∃u v : Nat,atReg H.env .seen u ∧ atReg H.env .dig v ∧ Header b n X s.line name i u ∧ Header b n X s.line name j v

theorem Pointers.grow {W : Tape F} {t : Nat}
    (a : Pointers H s name i j X n) (le : n≤t) (fr : ∀l≥27,W.ix l=X.ix l) :
    Pointers H s name i j W t:=by
  obtain ⟨k,l,a,b₀,h,g⟩:=a
  have next (i l : Nat) (u : Header b n X s.line name i l) : Header b t W s.line name i l:=by
    have lo:=u.base
    refine ⟨lo,u.endAt.trans le,u.cap,(fr _ lo).trans u.block,?_,(fr _ (by omega)).trans u.label,u.limit.trans le⟩
    rw [fr _ (by omega)];exact u.row
  exact ⟨k,l,a,b₀,next _ _ h,next _ _ g⟩

def Roots (H : File b) (s : Sheet F P) (name : Nat→Nat) (X : Tape F) (n : Nat) (v : Option (Nat×Nat)) :=
  ∀i j,v=some (i,j)→atReg H.env .inner (s.line.desk.s.g.block i) ∧
    atReg H.env .outer (s.line.desk.s.g.block j) ∧ Pointers H s name i j X n ∧
    atReg H.env .ti (name i) ∧ atReg H.env .tj (name j)

theorem fenced (L : Exact.Placed b pc miss hit prog) :
    Exact.Placed b pc miss hit (Scratch.fence prog):=by
  refine ⟨L.room,L.exit,L.yes,?_⟩
  intro j lt
  rw [Scratch.line,L.code j lt]
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12:=by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem record (I : InputROM b f) (H : File b)
    (cur : Cursor C x X σ n base addr)
    (a₁ : Header b n X s.line name i base) (a₂ : Header b n X s.line name j addr)
    (site : Lines b pc pins prog) (p : Banks H m R w u A M V) :
    ∃G,Run C I prog (atPC σ H pc) (.step (atPC σ G (pc+4))) 12 ∧
      Banks G m R w u A M V ∧ G.main .gram=H.main .gram ∧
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
    ⟨p.blocks,p.width,p.table,p.main,p.mb,p.vb,p.cap,p.four,p.room⟩,rfl,?_,?_,?_⟩
  · rw [←x₁];exact ownEnv H .inner (captured σ (.ptr 4))
  · rw [←x₂];exact ownEnv B .outer (captured σ (.ptr 7))
  refine ⟨base,addr,?_,?_,a₁,a₂⟩
  · rw [←cur.left];exact ownEnv G .seen (captured σ (.reg 4))
  rw [←cur.right];exact ownEnv Z .dig (captured σ (.reg 7))


def readNames : List Code := [.capture .ti (.ptr 4), .capture .tj (.ptr 7)]
def current (H : File b) (σ : State b f) :=
  WordBootGate.save (WordBootGate.save H .ti (labelAt σ (.ptr 4))) .tj (labelAt σ (.ptr 7))

theorem direct {I : InputROM b f}
    (cursor : Cursor C x X σ n (base+2) (addr+2))
    (a₁ : Header b n X s.line name i base) (a₂ : Header b n X s.line name j addr)
    (site : Lines b pc readNames prog) (p : Banks H m R w u A M V)
    (pos : σ.pc.val=pc) :
    Run C I prog ⟨σ,H⟩ (.step (atPC σ (current H σ) (pc+2))) 6 ∧
    Banks (current H σ) m R w u A M V ∧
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
  exact ⟨.more t₁ (.one t₂),⟨p.blocks,p.width,p.table,p.main,p.mb,p.vb,p.cap,p.four,p.room⟩,
    (ownEnv H .ti (captured σ (.ptr 4))).trans (congrArg Nat.cast l),
    (ownEnv B .tj (captured σ (.ptr 7))).trans (congrArg Nat.cast r)⟩

#print axioms record
end WordRAM.Native.Consult.Track


/-! Exactly one load on sender hit: current-table label IDs need not
be the stable physical metadata addresses of their live axes. -/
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
structure Layout (a : RollKernel.Recipe .rect (2*k) (4*k+1)) (b pc hit miss ret emptyPc : Nat)
    (prog : List Code) : Prop where
  search : Exact.Placed b pc miss hit prog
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
    (view : View h role j o vv xs owner dec R w M V (index σ 5) (index σ 6))
    (weights : Ix b → Word b) (L : Layout a b pc hit (emptyPc+5) ret emptyPc prog) (pos : At σ pc addr)
    (saveAgain : Lines b emptyPc save prog)
    (size : xs.length < 2^d)
    (mem : Threaded.Wired σ base m addr (grow d 0 xs)) (z : index σ 2=0)
    (p : Banks H m R w u A M V) (hu : index σ 5<m) (hv : index σ 6<m)
    (saved : Saved C x X σ n 2) (partner : Header b n X s.line name j (index σ 7))
    (headers : ∀ z∈xs, AliasHeader b n X s.line name (owner z) z.1)
    (start : Start prog inp (pack x X (hit+26)) n)
    (space : Small b (n+StencilRawRead.cost a.tab (width inp.n)))
    (buf : Buffer a.tab S (physical inp.n) (width inp.n) D X)
    (model : WordField.Model s.line name top S) (fit : top ≤ physical inp.n)
    (mj : j ∈ s.line.desk.shelf.axes) :
    ∃ τ J Y t, Run C (env C inp weights) prog ⟨σ,H⟩ (.step ⟨τ,J⟩) t ∧
      t ≤ d*Exact.charge R w + 42 + bump a inp ∧
      Banks J m R w u A M V ∧
      Buffer a.tab S (physical inp.n) (width inp.n) D Y ∧ (∀ l≥27, Y.ix l=X.ix l) ∧
      Start prog inp (pack x Y (hit+26)) (n+bump a inp) ∧
      Stay C x Y s j (n+bump a inp) (emptyPc+5) ret τ ∧ J.main .gram=H.main .gram ∧ Roots J s name Y (n+bump a inp) (choose s j) := by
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
end WordRAM.Native.Consult.Track


/-! Exactly one load on sender hit: current-table label IDs need not
be the stable physical metadata addresses of their live axes. -/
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
variable {Y Z : Tape F} {l gatePc exit stage : Nat} {js : List Nat}
structure Sequence (a : RollKernel.Recipe .rect (2*k) (4*k+1))
    (b gatePc pc hit emptyPc ret exit : Nat) (prog : List Code) : Prop where
  full : Layout a b pc hit (emptyPc+5) ret emptyPc prog
  load : Lines b gatePc (lead pc exit) prog
  again : Lines b emptyPc save prog
  inc : Lines b (emptyPc+5) (repeatAt gatePc) prog
  room : Small b 28
  endRoom : Small b exit

def rate (a : RollKernel.Recipe .rect (2*k) (4*k+1)) (inp : Input F P) (d R w : Nat) :=
  d*Exact.charge R w + 55 + bump a inp

theorem sweep (h : Enabled T sc inp s)
    (weights : Ix b → Word b) (L : Sequence a b gatePc pc hit emptyPc ret exit prog)
    (size : xs.length < 2^d)
    (mem : LoadedTree X b f base m (grow d 0 xs))
    (headers : ∀ z∈xs, AliasHeader b n X s.line name (owner z) z.1)
    (model : WordField.Model s.line name top S) (fit : top ≤ physical inp.n)
    (entries : ListOK (Listing h X role o xs owner dec R w M V name b n m) X n l js)
    (cur : Y.ix 27=l) (same : Same X Y)
    (small : n≤stage) (pos : σ.pc.val=gatePc)
    (bank : Banks H m R w u A M V)
    (saved : Saved C x Y σ stage 2)
    (start : Start prog inp (pack x Y (hit+26)) stage)
    (space : Small b (stage+js.length*bump a inp))
    (buf : Buffer a.tab S (physical inp.n) (width inp.n) D Y) :
    ∃ τ J Z t z, Run C (env C inp weights) prog ⟨σ,H⟩ (.step ⟨τ,J⟩) t ∧
      t ≤ js.length*rate a inp d R w + 3 ∧
      z ≤ stage+js.length*bump a inp ∧
      Banks J m R w u A M V ∧
      Buffer a.tab S (physical inp.n) (width inp.n) D Z ∧ Same X Z ∧ Z.ix 27=l+3*skips s js ∧
      Start prog inp (pack x Z (hit+26)) z ∧
      Stops C x Z (result s js) z ret exit τ ∧ J.main .gram=H.main .gram ∧ Roots J s name Z z (result s js) := by
  induction js generalizing σ H l Y stage with
  | nil =>
    obtain ⟨lo,le,endList⟩ := entries
    have endY := (same _ lo).trans endList
    obtain ⟨τ,run,a',last,_⟩ := check (I:=env C inp weights) (H:=H) L.load L.room saved pos cur (by omega)
      (space.down (by omega))
    rw [ite_eq_left endY,idx_eq L.endRoom] at last
    exact ⟨τ,H,Y,3,stage,run,by simp,by simp,bank,buf,same,by simpa [skips] using cur,start,⟨last,a'⟩,rfl,fun _ _ h=>nomatch h⟩
  | cons j js ih =>
    obtain ⟨item,tail⟩ := entries
    have lo := item.lo
    have range := item.endAt
    have beyond := item.beyond
    have cap : Small b (stage+bump a inp) := by
      rw [List.length_cons,Nat.succ_mul] at space
      exact space.down (by omega)
    have le : Small b (l+3) := cap.down (by omega)
    have high := same l lo
    have good : X.ix l≤stage := by have := item.partner.endAt;omega
    obtain ⟨ρ,init,saf,pρ,z,r,e₅,e₆⟩ := enter (I:=env C inp weights) (H:=H) L.load L.room
      saved pos cur (by omega) (le.down (by omega)) (by omega) (by omega) (L.full.search.room.down (by omega))
    rw [high] at r
    rw [same _ (by omega)] at e₅ e₆
    rw [same _ (by omega)] at pρ
    have wired := mem ρ (fun t h₁ st => (saf.high _ (by omega) st).trans (same _ h₁))
    obtain ⟨vv,view⟩ := item.view
    rw [←e₅,←e₆] at view
    have partner := item.partner.move item.beyond small same
    rw [←r] at partner
    obtain ⟨τ,J,W,t,body,cost,panel,v,keep,pre,done,gr,roots⟩ := attempt h view weights L.full pρ L.again
      size wired z bank (e₅.symm ▸ item.left) (e₆.symm ▸ item.right) saf partner
      (fun z mz => (headers z mz).move small same)
      start cap buf model fit item.mem
    have frozen : Same X W := fun t ht => (keep t (by omega)).trans (same t ht)
    have cursor := (keep 27 (by decide)).trans cur
    have run := init.append body
    rw [firstResult,List.length_cons,Nat.succ_mul,Nat.succ_mul,skips]
    unfold Stay at done
    cases e : choose s j with
    | some ij =>
      rw [e] at done roots
      refine ⟨τ,J,W,_,_,run,?_,by omega,panel,v,frozen,?_,pre,done,gr,roots⟩
      · unfold rate;omega
      simp [cursor]
    | none =>
      rw [e] at done
      obtain ⟨η,repeatRun,d',p'⟩ := resume (I:=env C inp weights) (H:=J) L.inc L.room
        done.2 done.1 cursor le (L.load.cap.down (Nat.le_add_right ..))
      have next : Same X (advance W (l+3)) := fun t ht =>
        (advance_keep _ _ _ (by omega)).trans (frozen t ht)
      obtain ⟨ξ,K,Z,q,g,rest,cq,cg,fin,bc,fm,ptr,pr,last,bg,savedRoots⟩ :=
        ih tail (Y:=advance W (l+3)) rfl next (by omega) p' panel d'
          (advanceStart pre (by omega)) (space.down (by rw [List.length_cons,Nat.succ_mul];omega))
          (advanceBuffer v _)
      refine ⟨ξ,K,Z,_,g,(run.append repeatRun).append rest,?_,by omega,fin,bc,fm,?_,pr,last,bg.trans gr,savedRoots⟩
      · unfold rate at cq ⊢;omega
      simp only [Option.isSome_none,Bool.false_eq_true,ite_false];omega

theorem probe (h : Enabled T sc inp s)
    (weights : Ix b → Word b) (L : Sequence a b (gatePc+5) pc hit emptyPc ret exit prog)
    (beginLoop : Lines b gatePc save prog)
    (size : xs.length < 2^d)
    (mem : LoadedTree X b f base m (grow d 0 xs))
    (headers : ∀ z∈xs, AliasHeader b n X s.line name (owner z) z.1)
    (model : WordField.Model s.line name top S) (fit : top ≤ physical inp.n)
    (entries : ListOK (Listing h X role o xs owner dec R w M V name b n m) X n l (s.line.desk.domain role))
    (cur : X.ix 27=l) (pos : σ.pc.val=gatePc)
    (bank : Banks H m R w u A M V)
    (saved : Display C x X σ n)
    (start : Start prog inp (pack x X (hit+26)) n)
    (space : Small b (n+(s.line.desk.domain role).length*bump a inp))
    (buf : Buffer a.tab S (physical inp.n) (width inp.n) D X) :
    ∃ τ J Z t z, Run C (env C inp weights) prog ⟨σ,H⟩ (.step ⟨τ,J⟩) t ∧
      t ≤ (s.line.desk.domain role).length*rate a inp d R w + 8 ∧
      z ≤ n+(s.line.desk.domain role).length*bump a inp ∧
      Banks J m R w u A M V ∧
      Buffer a.tab S (physical inp.n) (width inp.n) D Z ∧ Same X Z ∧ Z.ix 27=l+3*skips s (s.line.desk.domain role) ∧
      Start prog inp (pack x Z (hit+26)) z ∧
      Stops C x Z (s.line.desk.probe role) z ret exit τ ∧ J.main .gram=H.main .gram ∧ Roots J s name Z z (s.line.desk.probe role) := by
  obtain ⟨ρ,first,next,d₀,_⟩ := stash (H:=H) (I:=env C inp weights)
    beginLoop L.full.low saved pos
  obtain ⟨τ,J,Z,t,z,run,bound,post⟩ := sweep h weights L size mem headers model fit entries
    cur (fun _ _ => rfl) (Nat.le_refl _) next bank d₀ start space buf
  exact ⟨τ,J,Z,5+t,z,first.append run,by omega,post⟩


#print axioms probe
end WordRAM.Native.Consult.Track



/-! Relocate only the gate, name selection and restoration by one
word to insert the physical alias load. Retain the existing release
and edit ports. -/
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
open StencilRelink (Buffer Frame)
open FiveStore (Store Op)
open FiveStoreBudget (tick credit adds forced)
open FiveBill (cells touches)
open RollKernel (Recipe)
open PortBill (physical)
open FiveBound (width)
variable {X Y : Tape F} {N w m D ret : Nat} {S T : FiveStore.Store F} {op : Op F}
  {front back : List Code} {a : Recipe .rect (2*k) (4*k+1)}

namespace Portal.Track
open WordAudit.Foreign.Notify (segments)
open WordRAM.Native.Probe (Lines)

open Joined (Exits exits save reload)
open WordAudit.Foreign.Select (block)



def control (pc : Nat) (o : Exits) :=
  [Code.ordinary (.iszero (.reg 1) o.zero)] ++ ([Code.ordinary (.jump o.appeal)] ++
  (save ++ (activate ++ (block (pc+8) (pc+68) (pc+73) ++ (reload o.found ++ (reload o.absent ++
  (Exact.ins (pc+78) o.failed (pc+91) ++ ([Consult.Alias.readHeader] ++ (Consult.gate (pc+92) o.failed ++
  (Consult.Track.pins ++ (Consult.stepTo (pc+99) ++ (Consult.Track.readNames ++ Consult.restore))))))))))))

def anchor (front : List Code) (o : Exits) :=
  front++control front.length o

def program (a : Recipe .rect (2*k) (4*k+1)) (front : List Code) (o : Exits)
    (back : List Code) :=
  executable a (anchor front o) (exits front.length o) back

structure Map (a : Recipe .rect (2*k) (4*k+1)) (b pc : Nat) (o : Exits) (q : List Code) : Prop where
  pick : Consult.Track.Layout a b (pc+78) (pc+91) o.failed pc o.zero q
  yes : Lines b (pc+1) [.ordinary (.jump o.appeal)] q
  push : Lines b (pc+2) save q
  setup : Lines b (pc+6) activate q
  process : Lines b (pc+8) (block (pc+8) (pc+68) (pc+73)) q
  hit : Lines b (pc+68) (reload o.found) q
  miss : Lines b (pc+73) (reload o.absent) q

theorem assembled {o : Exits}
    (cap : Small b (front.length+117)) (bad : Small b o.failed) (zero : Small b o.zero) :
    Map a b front.length o (program a front o back) := by
  have len : (anchor front o).length=front.length+117 := by
    rw [anchor,List.length_append];rfl
  have low : Lines b front.length (control front.length o) (program a front o back) := by
    refine ⟨cap,?_⟩
    intro i hi
    unfold program executable library anchor
    simp only [List.append_assoc,List.getD,
      List.getElem?_append_right (Nat.le_add_right front.length i),Nat.add_sub_cancel_left,
      List.getElem?_append_left hi]
  unfold control at low
  obtain ⟨test,rest⟩:=segments low
  obtain ⟨yes,rest⟩:=segments rest
  obtain ⟨push,rest⟩:=segments rest
  obtain ⟨setup,rest⟩:=segments rest
  obtain ⟨process,rest⟩:=segments rest
  obtain ⟨hit,rest⟩:=segments rest
  obtain ⟨miss,rest⟩:=segments rest
  obtain ⟨search,rest⟩:=segments rest
  obtain ⟨header,rest⟩:=segments rest
  obtain ⟨gate,rest⟩:=segments rest
  obtain ⟨pins,rest⟩:=segments rest
  obtain ⟨order,rest⟩:=segments rest
  obtain ⟨literal,copy⟩:=segments rest
  have p:=corePort a (anchor front o) (exits front.length o) back .consult
  rw [len] at p
  exact ⟨⟨⟨cap.down (by omega),bad,cap.down (by omega),search.line⟩,header,gate,pins,order,literal,copy,p,test,
    cap.down (by omega),zero⟩,yes,push,setup,process,hit,miss⟩

def stationed {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) (front : List Code)
    (o : Exits) (exit : Nat) (back : List Code) :=
  program a (front ++ roster front.length exit) (retry front.length o) back

theorem station {b k exit : Nat} {a : Recipe .rect (2*k) (4*k+1)}
    {front back : List Code} {o : Exits}
    (cap : Small b (front.length+140)) (stop : Small b exit) :
    let pc := front.length
    let q := stationed a front o exit back
    Map a b (pc+23) (retry pc o) q ∧
    Consult.Track.Sequence a b (pc+5) (pc+101) (pc+114) (pc+14) (pc+23) exit q ∧
    Lines b pc Consult.save q := by
  let pc := front.length
  let q := stationed a front o exit back
  have len : (front ++ roster pc exit).length=pc+23 := by rw [List.length_append];rfl
  have placed : Map a b (pc+23) (retry pc o) q := by
    have m := assembled (a:=a) (front:=front++roster pc exit)
      (back:=back) (o:=retry pc o) (b:=b)
      (by rw [len];exact cap)
      (cap.down (show pc+19≤pc+140 by omega))
      (cap.down (show pc+14≤pc+140 by omega))
    rw [len] at m;exact m
  have more : Lines b pc (roster pc exit) q := by
    refine ⟨cap.down (show pc+23≤pc+140 by omega),?_⟩
    intro i hi
    unfold pc at hi
    unfold q stationed program executable library anchor pc
    simp only [List.append_assoc,List.getD,
      List.getElem?_append_right (Nat.le_add_right front.length i),Nat.add_sub_cancel_left,
      List.getElem?_append_left hi]
  unfold roster at more
  obtain ⟨first,rest⟩ := segments more
  obtain ⟨lead,rest⟩ := segments rest
  obtain ⟨again,inc⟩ := segments rest
  exact ⟨placed,⟨placed.pick,lead,again,inc,cap.down (by omega),stop⟩,first⟩

#print axioms station
end Portal.Track
end WordRAM.FieldCPU

