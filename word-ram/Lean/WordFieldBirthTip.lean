import WordFieldBirthBudget
import WordFieldDirectGate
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

namespace Rise
open Raw.Birth (Packet leftPrice rightPrice)
open Centers (Row)
variable {z old:Sheet F P} {d₀ sender:Nat} {g:Bool}

open Centers (Assembled addressPair)
variable {base N start : Nat} {tag ctr : Nat→Nat} {buf:Nat→Nat→Int}
  {rd:Ready sc u old}

open Low32 (Const)
open Low32.Ingest (bit)
open Low32.Chrono.Tint (Reads load)
open Low32.Chrono.Tint.Photo (Archive shows)
open WordWide (lit)
open Raw.Affine (boss oldTip)
variable {ρ:Env b} {e e₁ e₂:Expr} {val:Int} {slot page:Nat}

open Low32.Chrono (tracks)
open Low32.Chrono.Tint (Model number)
open PortBill renaming physical → capacityN
open WordBootGate (save captureAt ownEnv)
open WordBootWeightInit (litAt)
open WordBootWeightAbs (compAt)
open Reentry (ReadyFile)
open Seeds (Kept)
variable {limit price:Nat}

open Seeds (test stepped branch jump)

open Low32.Chrono (Index)
open Low32.Chrono.Relay (Live)
open Low32.Salary.Roster.Journal (Placed)

/-- Tip emission changes only a newly allocated raw-price pointer. -/
structure Relay (a:Sheet F P) (H D:File b):Prop where
  general:∀p,Small b p→∀j,Small b j→∀k,Small b k→p≠13 ∨ j=0 ∨ k≠0→
     get D.main .gram p j k=get H.main .gram p j k
  old:∀i∈axes a,∀d,d≤4→get D.main .gram 13 (i+1) d=get H.main .gram 13 (i+1) d

theorem installTip (account:Ledger H sc u a V M dec m [])
    (en:Enabled T sc u a) (input:WordSize.Axis.Integers sc u W)
    (tr:Debit ok G post' E bill) (step:ok.step=some post')
    (o:Focused sc u post' V M dec m j)
    (cover:WordRoll.Covers dec (grand u)) (big:maxPrice u W≤K)
    (front tail:List Code) (pc:Small b (front.length+24))
    (cfg:Const H.env) (dig:atReg H.env .dig 0) (hit:atReg H.env .hit m) (tab:TripleTable H V M m r w K)
    (top:Placed H.main post') (ix:Index H.main (capacityN u.n) post'.book)
    (map:tracks H.main 0 (capacityN u.n) (number post'.line.desk))
    (live:Live H.main (capacityN u.n) post'.line.desk.s)
    (fit:Small b (capacityN u.n))
    (flag:atReg H.env .blk (Stamp.added a bill).toNat)
    (org:get H.main .gram 13 0 1=j)
    (room:RoomFor b 2 1 K w 1 1) (sm:Small b (m+1)) :
    let n:=m+(Stamp.added a bill).toNat
    ∃D q V' M',Run C I (front++install front.length++tail) (atPC σ H front.length)
      (.step (atPC σ D (front.length+25))) q ∧ q≤135+birthFee r w m ∧
      TripleTable D V' M' n r w K ∧ ReadyFile D n ∧
      (∀l<m,V' l=V l ∧ M' l=M l) ∧
      Relay a H D ∧
      get D.main .gram 13 0 1=j ∧
      Ledger D sc u post' V' M' dec n (Raw.birth a post') := by
  dsimp only
  obtain ⟨gate,p,_,eq,_⟩:=Stamp.canonical tr
  have use:=tested (C:=C) (I:=I) (σ:=σ) front tail (pc.down (by omega)) flag
  rw [←eq] at use flag ⊢
  cases gate with
  | none=>
    refine ⟨H,6,V,M,.one use,by omega,tab,⟨hit,flag,dig,cfg⟩,fun _ _=>⟨rfl,rfl⟩,⟨fun _ _ _ _ _ _ _=>rfl,fun _ _ _ _=>rfl⟩,org,?_⟩
    exact account.debit tr p (Nat.le_refl _) (fun _ _=>⟨rfl,rfl⟩) (fun _ _ _ _=>rfl) (fun e=>nomatch e)
  | some t=>
    let k:=Desk.spare (Stamp.rest a.book.cs (Stamp.Snapshot.loss a bill))
    have head:post'.book.cs=k::Stamp.rest a.book.cs (Stamp.Snapshot.loss a bill):=p.order
    have mk:k∈post'.book.cs:=by rw [head];simp
    have new:k∉Stamp.rest a.book.cs (Stamp.Snapshot.loss a bill):=fun m=>Nat.lt_irrefl _ (Desk.spareGt m)
    have fresh:=(attached tr mk new).fresh
    obtain ⟨i,loc,row⟩:=(account.send _ (tipSource tr mk fresh).1 (by simp)).1
    have bound:=(Packed.high en.legal en.reached).2
    have after:=(Packed.high en.legal (en.move step).reached).2
    have l:(front++guard front.length).length=front.length+1:=by rw [List.length_append];rfl
    obtain ⟨D,q,V',M',run,cost,u,c,f,_,pr,ext⟩:=supply (C:=C) (I:=I) (σ:=σ)
      en input tr step head new row o cover big (front++guard front.length) tail (pc.down (by rw [l]))
      cfg hit tab top ix map live after bound fit loc org room sm
    rw [l] at run
    rw [install,←List.append_assoc front] at use ⊢
    refine ⟨D,6+q,V',M',.more use run,by omega,u,⟨c.dst,c.blk,c.dig,c.fixed⟩,ext,?_,?_,?_⟩
    · refine ⟨fun _ hd _ ht _ hc ne=>f.other _ hd _ ht _ hc (by omega),?_⟩
      intro i mi q hq
      have ne:i≠tip post'.book k:=fun e=>fresh (e ▸ mi)
      exact f.other _ (cfg.space.down (by decide)) _ (fit.down (bound _ mi)) _ (cfg.space.down (by omega)) (by omega)
    · exact (f.other _ (cfg.space.down (by decide)) 0 small_zero 1 (cfg.space.down (by decide)) (by omega)).trans org
    exact account.withBirth tr p (k:=k) rfl fresh cfg.space (fun i mi=>fit.down (bound i mi)) f ext pr


#print axioms installTip
end Rise
end Account
end Bias
end WordRAM.Native
