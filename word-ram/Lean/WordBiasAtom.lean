import WordBiasUpdate
import WordBiasBorn
namespace WordRAM.Native
open Ordinary WordGram ParityCode ParityPrice Lean.Grind WordPairMachine
  WordForest25 ForestLine.Executable WordRelative WordRelative.Signed
open PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordOrbit WordRelative.Source WordRadixTrace WordTags 
open PortController (grand)
set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {T : TensorBlocks.Table} {a : Sheet F P}
  {b f m r w W : Nat} {H : File b} {σ : State b f}
  {C : Codec F f} {I : InputROM b f} {code : List Code}
  {V : Store} {M : Nat → Int} {dec : Coord→Option Nat}
  {h : Enabled T sc u a} {x : a.line.desk.s.Sender}
  {o y : Nat→Int} {i j k : Nat}



namespace Bias
open Alarm (bias halfTag Label Ground)
open Stitch (putAt before Resident)
open Linear (Rule RoomFor)
open WordClockMin (hgt role)
open WordSize (mainAxis maxPrice)
open WordBootAuxCPU (atPC)
open WordOrbit.Address (axes)
open Low32.Salary (parent)
open Reopen (tip)
variable {K n d : Nat} {D : File b}
  {post' : Sheet F P} {ok : Ready sc u a} {G E:PortLedger.Record} {bill:Bill}

open WordWide (lit)
def source (e:Expr):Expr := .load .gram (lit 13) e (.reg .labels)
def pairRows : List (Expr × Expr) :=
  [(source (.reg .outer),.reg .labels),(source .zero,.reg .labels)]
def newTip := edit 0 pairRows 1 1

theorem readSource (cn:Low32.Const H.env) (read:get H.main .gram 13 n 1=i)
    {e:Expr} (ad:∀D, Dynamic.Same H D → Eval D.main D.env e n 1) :
    Dynamic.Exact H (source e) i := by
  intro D s
  have a:=s.const cn
  have same : get D.main .gram 13 n 1=i:=by unfold get;rw [s.tape];exact read
  rw [←same]
  exact ⟨30,.load (a.literal 13 (by decide)) (ad D s) (var_read a.one),by decide⟩

theorem feedTip (cn:Low32.Const H.env) (nreg:atReg H.env .outer n)
    (read:get H.main .gram 13 n 1=i) (origin:get H.main .gram 13 0 1=j) :
    Dynamic.Feed H pairRows (duo i j) := by
  have one:=readReg cn.one (by decide) (by decide)
  exact .cons (readSource cn read (fun D s=>var_read (r:=.outer)
    ((s.env .outer (by decide) (by decide)).trans nreg))) one
    (.cons (readSource cn origin (fun _ _=>zero_read)) one .nil)

structure TipFrame (H D:File b) (n m:Nat) : Prop where
  row:get D.main .gram 13 (n+1) 0=m
  other:∀p,Small b p→∀l,Small b l→∀q,Small b q→
    p≠13 ∨ l≠n+1 ∨ q≠0 → get D.main .gram p l q=get H.main .gram p l q

theorem TipFrame.kept (a:Published H n m)
    (eq:D.main .gram=(put H.main .gram 13 (n+1) 0 m) .gram) : TipFrame H D n m := by
  have s:=a.fixed.space
  have t:=a.src.small
  have l:=s.down (show 13≤66 by decide)
  have z:=s.down (show 0≤66 by decide)
  constructor
  · unfold get;rw [eq];simp [put,idx_eq t,idx_eq l,idx_eq z,decode a.dst.fit]
  intro p sp j sj q sq neq
  unfold get;rw [eq];simp [put,idx_eq sp,idx_eq sj,idx_eq sq]
  grind only

def birthFee (r w m:Nat):=2144+Dynamic.fee r w m 2

theorem tipAtom (h:Enabled T sc u a) (input:WordSize.Axis.Integers sc u W)
    (tr:Debit ok G post' E bill) (step:ok.step=some post') (mk:k∈post'.book.cs)
    (fresh:tip post'.book k∉axes a)
    (row:Label sc (Ground u) V M dec m i (Raw.offset a (parent post'.line (tip post'.book k))))
    (o:Focused sc u post' V M dec m j)
    (cover:WordRoll.Covers dec (grand u)) (big:maxPrice u W≤K)
    (front tail:List Code) (pc:Small b (front.length+18))
    (tab:TripleTable H V M m r w K) (cfg:Published H (tip post'.book k) m)
    (src:atReg H.env .outer (parent post'.line (tip post'.book k)+1:Nat))
    (loc:get H.main .gram 13 (parent post'.line (tip post'.book k)+1) 1=i)
    (org:get H.main .gram 13 0 1=j)
    (room:RoomFor b 2 1 K w 1 1) (sm:Small b (m+1)) :
    ∃D q V' M',Run C I (front++newTip++tail) (atPC σ H front.length)
      (.step (atPC σ D (front.length+19))) q ∧ q≤birthFee r w m ∧
      TripleTable D V' M' (m+1) r w K ∧ Published D (tip post'.book k) (m+1) ∧
      TipFrame H D (tip post'.book k) m ∧ 0<m ∧
      Label sc (Ground u) V' M' dec (m+1) m (post'.book.p (tip post'.book k)) ∧
      (∀l<m,V' l=V l ∧ M' l=M l) := by
  obtain ⟨z,v,rule,pos,f⟩:=newborn h input tr step mk fresh row o cover big
  obtain ⟨D,q,go,cost,s,u,e⟩:=mutate (es:=pairRows) (C:=C) (I:=I) (σ:=σ) front tail pc tab
    (d':=0) (by decide) cfg rule room sm (by simp [duo]) (feedTip cfg.fixed src loc org)
  exact ⟨D,q,_,_,go,cost,s,u,.kept cfg e,pos,f,
    fun l lt=>⟨before _ _ lt,before _ _ lt⟩⟩

#print axioms tipAtom
end Bias
end WordRAM.Native
