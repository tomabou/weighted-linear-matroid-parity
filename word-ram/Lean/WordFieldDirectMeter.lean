import WordFieldDirectLedger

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

namespace Account
variable {V':Store} {M':Nat→Int} {U:File b} {loss:Option Nat} {gate:Option (Stamp.Birth F P)}
  {todo:List Nat} {X:ParityPrice.Lex P}

theorem Ledger.updateAt (account:Ledger H sc u a V M dec m (x.val::todo))
    (en:Enabled T sc u a) (input:WordSize.Axis.Integers sc u W)
    (source:Supply sc u a x V M dec m i j k)
    (cover:WordRoll.Covers dec (grand u)) (big:2*maxPrice u W≤K)
    (front tail:List Code) (pc:Small b (front.length+37))
    (tab:TripleTable H V M m r w K)
    (cfg:Published H x.val m) (src:Locations H i j k)
    (room:RoomFor b 3 1 K w 1 1) (room2:RoomFor b 1 1 K w 2 2)
    (sm:Small b (m+2)) (ok:Ready sc u a) (width:Small b (PortBill.physical u.n)) :
    ∃D q V' M',Run C I (front++issue++tail) (atPC σ H front.length)
      (.step (atPC σ D (front.length+38))) q ∧ q≤fee r w m ∧
      TripleTable D V' M' (m+2) r w K ∧ Published D x.val (m+2) ∧
      Patched H D x.val m ∧ (∀l<m,V' l=V l ∧ M' l=M l) ∧
      Ledger D sc u a V' M' dec (m+2) todo := by
  obtain ⟨D,q,V',M',run,cost,t,c,f,u,v,ext⟩:=update (C:=C) (I:=I) (σ:=σ)
    en input source cover big front tail pc tab cfg src room room2 sm
  exact ⟨D,q,V',M',run,cost,t,c,f,ext,account.drop ok cfg.fixed.space
    (fun i mi=>width.down ((Packed.high en.legal en.reached).2 i mi)) f ext u v⟩

theorem Ledger.tipAt (account:Ledger H sc u a V M dec m [])
    (en:Enabled T sc u a) (input:WordSize.Axis.Integers sc u W)
    (tr:Debit ok G post' E bill) (step:ok.step=some post')
    (patch:Stamp.Patch a.book post'.book loss gate) (kdef:k=Desk.spare (Stamp.rest a.book.cs loss))
    (mk:k∈post'.book.cs) (fresh:tip post'.book k∉axes a)
    (o:Focused sc u post' V M dec m j)
    (cover:WordRoll.Covers dec (grand u)) (big:maxPrice u W≤K)
    (front tail:List Code) (pc:Small b (front.length+18))
    (tab:TripleTable H V M m r w K) (cfg:Published H (tip post'.book k) m)
    (src:atReg H.env .outer (parent post'.line (tip post'.book k)+1:Nat))
    (org:get H.main .gram 13 0 1=j)
    (room:RoomFor b 2 1 K w 1 1) (sm:Small b (m+1)) (width:Small b (PortBill.physical u.n)):
    ∃D q V' M',Run C I (front++newTip++tail) (atPC σ H front.length)
      (.step (atPC σ D (front.length+19))) q ∧ q≤birthFee r w m ∧
      TripleTable D V' M' (m+1) r w K ∧ Published D (tip post'.book k) (m+1) ∧
      TipFrame H D (tip post'.book k) m ∧ (∀l<m,V' l=V l ∧ M' l=M l) ∧
      Ledger D sc u post' V' M' dec (m+1) (Raw.birth a post') := by
  obtain ⟨i,loc,row⟩:=(account.send _ (tipSource tr mk fresh).1 (by simp)).1
  obtain ⟨D,q,V',M',run,cost,t,c,f,_,new,ext⟩:=tipAtom (C:=C) (I:=I) (σ:=σ)
    en input tr step mk fresh row o cover big front tail pc tab cfg src loc org room sm
  exact ⟨D,q,V',M',run,cost,t,c,f,ext,account.withBirth tr patch kdef fresh cfg.fixed.space
    (fun i mi=>width.down ((Packed.high en.legal en.reached).2 i mi)) f ext new⟩

#print axioms Ledger.tipAt
#print axioms Ledger.updateAt
end Account
end Bias
end WordRAM.Native
