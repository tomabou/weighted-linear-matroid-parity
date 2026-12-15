import WordThreadRoute

/-! One complete native candidate attempt from an actual lookup tree,
ordinary three-word headers and the current buffered shelf. No stored
query answers, no dense pair-address table and no semantic branch. -/
namespace WordRAM.Native.Exact
open Mixed Ordinary ParityCode ParityPrice Lean.Grind Probe Dense Threaded WordPairMachine
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1700000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {b f m t n pc done hit addr base x y l r : Nat}
  {H : File b} {σ τ : State b f} {v : Nat → Lex P}
  {R w u A : Nat} {M : Nat → Int} {V : Store} {X : Lex P}
  {C : Codec F f} {I : InputROM b f} {prog : List Code}

open WordFredman
open ParityGuard ForestLine.Executable PortChart.Exit.RoundState.Rotor
variable {a : Sheet F P} {inp : Input F P} {T : TensorBlocks.Table} {h : Enabled T sc inp a}
  {j d s t : Nat} {role : Role} {o vv : Nat → Int} {xs : List Cell} {name : Cell → Nat}
  {dec : Coord → Option Nat}

theorem returned (view : View h role j o vv xs name dec R w M V (index σ 5) (index σ 6))
    (C : Codec F f) (I : InputROM b f) (L : Placed b pc done hit prog) (start : At σ pc addr)
    (size : xs.length < 2^d)
    (mem : Threaded.Wired σ base m addr (grow d 0 xs)) (z : index σ 2=0)
    (p : Banks H m R w u A M V) (hu : index σ 5<m) (hv : index σ 6<m) :
    ∃ τ J k, Run C I prog ⟨σ,H⟩ (.step ⟨τ,J⟩) k ∧ k ≤ d*charge R w+1 ∧
      Keep σ τ ∧ Banks J m R w u A M V ∧
      (a.line.desk.sender j = none → τ.pc.val=done) ∧
      (∀ i, a.line.desk.sender j = some i → τ.pc.val=hit ∧
        ∃ z∈xs, z.1=index τ 4 ∧ name z=i) := by
  let val := cmp sc a role j name
  have sorted : xs.Pairwise (fun x y => val x ≤ val y) := by
    refine List.Pairwise.imp ?_ view.order
    intro x y e
    unfold val cmp
    rw [scale]
    grind only
  have pre : prefixOK (before val) xs := by
    apply List.Pairwise.imp _ sorted
    intro x y e
    simp only [before,decide_eq_true_eq]
    exact Std.le_trans e
  obtain ⟨_,height,sub⟩ := balanced val size pre 0
  obtain ⟨τ,J,k,run,b,keep,panel,res⟩ :=
    search val C I L start mem z p hu hv (fun z m => view.matches _ (sub m))
  refine ⟨τ,J,k,run,Nat.le_trans b (Nat.succ_le_succ (Nat.mul_le_mul_right _ height)),
    keep,panel,?_⟩
  have sol := solves val size sorted 0
  have win := winner view sol
  rw [←win]
  cases state : look val (grow d 0 xs) with
  | none =>
    rw [state] at res
    exact ⟨fun _ => res,fun _ bad => nomatch bad⟩
  | some z =>
    obtain ⟨x,y⟩ := z
    rw [state] at res
    refine ⟨(fun bad => nomatch bad),fun i mi => ⟨res.1,?_⟩⟩
    rw [state] at sol
    exact ⟨(x,y),sol.1,res.2.1.symm,Option.some.inj mi⟩

end WordRAM.Native.Exact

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

structure Layout (a : RollKernel.Recipe .rect (2*k) (4*k+1)) (b pc hit miss ret emptyPc : Nat)
    (prog : List Code) : Prop where
  search : Exact.Placed b pc miss hit prog
  reject : Lines b hit (gate hit miss) prog
  order : Lines b (hit+3) (stepTo (hit+3)) prog
  copy : Lines b (hit+14) restore prog
  site : Site prog (StencilRawRead.cmd a.tab) (hit+19) ret
  test : Lines b ret [.ordinary (.iszero (.reg 1) emptyPc)] prog
  low : Small b 26
  fail : Small b emptyPc

def nextPC (s : Sheet F P) (j miss ret emptyPc : Nat) : Nat :=
  match s.line.desk.pick j with
  | none => miss
  | some (i,j) => exitPC s.line i j ret emptyPc

def After (a : RollKernel.Recipe .rect (2*k) (4*k+1)) (C : Codec F f)
    (inp : Input F P) (x : Ctrl F P) (X : Tape F) (S : FiveStore.Store F) (s : Sheet F P)
    (j n D miss ret emptyPc : Nat) (τ : State b f) :=
  τ.pc.val=nextPC s j miss ret emptyPc ∧
  match s.line.desk.pick j with
  | none => Saved C x X τ n 2
  | some (i,j) => ∃ Y, Buffer a.tab S (physical inp.n) (width inp.n) D Y ∧
      Frame a.tab (physical inp.n) D X Y ∧ Y.mem 1 = oriented s.line.desk (i,j) ∧
      τ=lower b C (pack x Y (exitPC s.line i j ret emptyPc))

theorem candidate (h : Enabled T sc inp s)
    (view : View h role j o vv xs owner dec R w M V (index σ 5) (index σ 6))
    (weights : Ix b → Word b) (L : Layout a b pc hit miss ret emptyPc prog) (pos : At σ pc addr)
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
    ∃ τ J t, Run C (env C inp weights) prog ⟨σ,H⟩ (.step ⟨τ,J⟩) t ∧
      t ≤ d*Exact.charge R w + 18 +
        (if (s.line.desk.pick j).isSome then StencilRawRead.cost a.tab (width inp.n) else 0) ∧
      Banks J m R w u A M V ∧ After a C inp x X S s j n D miss ret emptyPc τ := by
  obtain ⟨ρ,J,t,run,bound,keep,panel,notFound,found⟩ :=
    Exact.returned view C (env C inp weights) L.search pos size mem z p hu hv
  have safe := saved.kept L.low keep
  cases eq : s.line.desk.sender j with
  | none =>
    have skip : s.line.desk.pick j=none := by simp [Desk.pick,eq]
    refine ⟨ρ,J,t,run,?_,panel,?_⟩
    · rw [skip];simp only [Option.isSome_none, Bool.false_eq_true,ite_false];omega
    simp only [After,nextPC,skip]
    exact ⟨notFound eq,safe⟩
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
      refine ⟨go ρ miss,J,t+2,run.append gateRun,?_,panel,?_⟩
      · rw [skip];simp only [Option.isSome_none,Bool.false_eq_true,ite_false];omega
      simp only [After,nextPC,skip]
      exact ⟨idx_eq L.search.exit,(cur.jump miss).keep⟩
    have use : s.line.desk.pick j=some (i,j) := by simp [Desk.pick,eq,e]
    rw [ite_eq_right e] at gateRun
    obtain ⟨ζ,l,order,d₁,y,pζ,ri,rj⟩ := names (I:=env C inp weights) (H:=J)
      L.order L.low (cur.jump (hit+3)) head partner (idx_eq L.reject.cap)
    obtain ⟨ξ,reset,pξ,d₂,e₁,e₂⟩ := back (I:=env C inp weights) (H:=J) L.copy L.low y pζ
    obtain ⟨Y,g,d₃,v,fm,out,read⟩ := consult sc J weights d₂ L.low pξ start space buf
      L.site L.test model fit mi mj (e₁.trans ri) (e₂.trans rj)
    refine ⟨_,J,_,(((run.append gateRun).append order).append reset).append read,?_,panel,?_⟩
    · simp only [use,Option.isSome_some,ite_true];omega
    simp only [After,nextPC,use]
    have small : Small b (exitPC s.line i j ret emptyPc) := by
      unfold exitPC;split
      · exact L.test.cap
      exact L.fail
    exact ⟨idx_eq small,Y,v,fm,out,rfl⟩

#print axioms candidate
end WordRAM.Native.Consult
