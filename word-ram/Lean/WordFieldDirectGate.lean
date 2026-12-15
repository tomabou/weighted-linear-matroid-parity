import WordFieldDirectMeter
import WordFieldRosterAssigned
import WordBiasSupply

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

open Low32 (Const)
open Low32.Chrono (Index tracks)
open Low32.Chrono.Tint (number)
open Low32.Chrono.Relay (Live)
open Low32.Salary.Roster.Journal (Placed)
open PortBill (physical)
variable {N : Nat}

def guard (pc:Nat) : List Code := [.branch (.reg .blk) .zero (pc+25)]
def install (pc:Nat) := guard pc ++ provision

theorem tested (front tail:List Code) (space:Small b front.length)
    (ix:atReg H.env .blk k):
    Tick C I (front++install front.length++tail) (atPC σ H front.length)
      (.step (atPC σ H (if k=0 then front.length+25 else front.length+1))) 6 := by
  unfold Tick Native.fetch atPC
  change Do C I (go σ front.length) H ((front++install front.length++tail).getD (idx b front.length).val _) _ _
  have ent := WordBootCell.embedded front (install front.length) tail 0 (by change 0<25;decide)
  rw [Nat.add_zero] at ent
  rw [idx_eq space,ent]
  let op := Do.branch (C:=C) (I:=I) (σ:=go σ front.length) (H:=H) (target:=front.length+25) (var_read ix) zero_read
  simp only [chosen,Ordinary.next,go,idx_eq space] at op
  split
  next hk => rw [ite_eq_left (by omega)] at op; exact op
  next hk => rw [ite_eq_right (by omega)] at op; exact op

/-- A single image selects its birth path from the billed event bit.
No key, tip, parent, gate structure, or parent row address is a parameter. -/
theorem Ledger.installAt (account:Ledger H sc u a V M dec m [])
    (en:Enabled T sc u a) (input:WordSize.Axis.Integers sc u W)
    (tr:Debit ok G post' E bill) (step:ok.step=some post')
    (o:Focused sc u post' V M dec m j)
    (cover:WordRoll.Covers dec (grand u)) (big:maxPrice u W≤K)
    (front tail:List Code) (pc:Small b (front.length+24))
    (cfg:Const H.env) (hit:atReg H.env .hit m) (tab:TripleTable H V M m r w K)
    (top:Placed H.main post') (ix:Index H.main (physical u.n) post'.book)
    (map:tracks H.main 0 (physical u.n) (number post'.line.desk))
    (live:Live H.main (physical u.n) post'.line.desk.s)
    (fit:Small b (physical u.n))
    (flag:atReg H.env .blk (Stamp.added a bill).toNat)
    (org:get H.main .gram 13 0 1=j)
    (room:RoomFor b 2 1 K w 1 1) (sm:Small b (m+1)) :
    let n:=m+(Stamp.added a bill).toNat
    ∃D q V' M',Run C I (front++install front.length++tail) (atPC σ H front.length)
      (.step (atPC σ D (front.length+25))) q ∧ q≤135+birthFee r w m ∧
      TripleTable D V' M' n r w K ∧ Const D.env ∧ atReg D.env .hit n ∧
      (∀l<m,V' l=V l ∧ M' l=M l) ∧
      (∀d,Small b d→d≠13→∀t,Small b t→∀c,Small b c→get D.main .gram d t c=get H.main .gram d t c) ∧
      get D.main .gram 13 0 1=j ∧
      Ledger D sc u post' V' M' dec n (Raw.birth a post') := by
  dsimp only
  obtain ⟨gate,p,_,eq,_⟩:=Stamp.canonical tr
  have use:=tested (C:=C) (I:=I) (σ:=σ) front tail (pc.down (by omega)) flag
  rw [←eq] at use ⊢
  cases gate with
  | none=>
    refine ⟨H,6,V,M,.one use,by omega,tab,cfg,hit,fun _ _=>⟨rfl,rfl⟩,fun _ _ _ _ _ _ _=>rfl,org,?_⟩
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
    refine ⟨D,6+q,V',M',.more use run,by omega,u,c.fixed,c.dst,ext,?_,?_,?_⟩
    · exact fun _ hd e _ ht _ hc=>f.other _ hd _ ht _ hc (.inl e)
    · exact (f.other _ (cfg.space.down (by decide)) 0 small_zero 1 (cfg.space.down (by decide)) (by omega)).trans org
    exact account.withBirth tr p (k:=k) rfl fresh cfg.space (fun i mi=>fit.down (bound i mi)) f ext pr

#print axioms Ledger.installAt
end Account
end Bias
end WordRAM.Native
