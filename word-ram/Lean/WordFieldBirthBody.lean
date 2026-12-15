import WordFieldBirthAccess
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


structure Room (b w K r limit price:Nat):Prop extends Seeds.Room b w K r limit price where
  long:RoomFor b 5 1 K w 1 1
  all:∀j,j+2≤limit→charge r w j≤price

theorem select (front tail:List Code) (pc:Small b (front.length+99))
    (tr:Debit rd G a E bill) (bk:Archive H.main old N)
    (_mem:x.val∈Raw.birth old a) (cfg:Published H x.val m):
    ∃q,Tick C I (front++block front.length++tail) (atPC σ H (front.length+6))
      (.step (atPC σ H (if role old x.val=.idle then front.length+7 else front.length+49))) q ∧
       q≤200:=by
  have mi:=oldLive tr x.property
  obtain ⟨q,e,l⟩:=seeRead (H:=H) cfg.fixed (slot:=16) (by decide) (prior cfg.fixed (.reg cfg.src))
  rw [bk.idle _ mi] at e
  have s:=branch (C:=C) (I:=I) (σ:=σ) (H:=H) (t:=front.length+49)
    (pc.down (show front.length+6≤_ by omega)) (WordBootCell.embedded front (block front.length)
      tail 6 (by change 6<100;decide)) e
  change q≤load waiting at l
  have cost:load waiting≤190:=by decide
  by_cases eq:role old x.val=.idle
  · rw [decide_eq_true eq,ite_eq_right (by decide)] at s
    rw [ite_eq_left eq];exact ⟨_,s,by omega⟩
  rw [decide_eq_false eq,ite_eq_left (by decide)] at s
  rw [ite_eq_right eq];exact ⟨_,s,by omega⟩

theorem write (front tail:List Code) (pc:Small b (front.length+99))
    (en:Enabled T sc u a) (input:WordSize.Axis.Integers sc u W)
    (cover:WordRoll.Covers dec (grand u)) (big:2*maxPrice u W≤K)
    (tr:Debit rd G a E bill) (room:Room b w K r limit price)
    (space:m+2≤limit) (size:Small b (capacityN u.n))
    (cfg:Published H x.val m) (t:TripleTable H V M m r w K) (feed:Feed H sc u old a V M dec m)
    (mem:x.val∈Raw.birth old a) (o:Ledger H sc u a V M dec m (x.val::todo)):
    ∃D q V' M',Run C I (front++block front.length++tail) (atPC σ H (front.length+6))
      (.step (atPC σ D (front.length+1))) q ∧ q≤5300+price ∧
      TripleTable D V' M' (m+2) r w K ∧ Published D x.val (m+2) ∧
      Patched H D x.val m ∧ (∀l<m,V' l=V l ∧ M' l=M l) ∧
      Ledger D sc u a V' M' dec (m+2) todo:=by
  obtain ⟨s,g,l⟩:=select (C:=C) (I:=I) (σ:=σ) front tail pc tr feed.oldTag mem cfg
  by_cases idle:role old x.val=.idle
  · rw [ite_eq_left idle] at g
    obtain ⟨i,j,d,h,dr,e,v⟩:=feed.first x mem idle _ cfg.fixed cfg.src
    obtain ⟨q,f,p,c,loc⟩:=openIdle (C:=C) (I:=I) (σ:=σ) front tail pc cfg h dr e
    let A:=setIdle H i j d
    have uu:TripleTable A V M m r w K:=⟨t.br,t.bw,t.aux,t.main,t.norm,t.size⟩
    have z:Ledger A sc u a V M dec m (x.val::todo):=⟨o.send,o.price⟩
    have len:(front++frontAt front.length).length=front.length+10:=by rw [List.length_append];rfl
    obtain ⟨D,q',V',M',run,cost,tab,pub,patch,ext,done⟩:=
      z.updateAt (x:=x) (C:=C) (I:=I) (σ:=σ) en input v cover big (front++frontAt front.length)
        (middle front.length++emit++jump front.length++tail)
        (pc.down (by rw [len];omega)) uu c loc room.full room.split (room.cap.down space) tr.after size
    rw [len] at run
    have same:Run C I (front++block front.length++tail) (atPC σ A (front.length+10))
        (.step (atPC σ D (front.length+48))) q':=by
      simp only [block,List.append_assoc] at run ⊢;exact run
    have back:Tick C I (front++block front.length++tail) (atPC σ D (front.length+48))
        (.step (atPC σ D (front.length+1))) 1:=
      WordBootAuxCPU.jumpAt (pc.down (show front.length+48≤_ by omega)) (WordBootCell.embedded front (block front.length) tail
        48 (by change 48<100;decide))
    have u:=room.tariff _ space
    refine ⟨D,_,V',M',.more g ((f.append same).append (.one back)),by omega,tab,pub,?_,ext,done⟩
    exact ⟨patch.first,patch.second,patch.other⟩
  rw [ite_eq_right idle] at g
  obtain ⟨i,j,k,d,h,dr,y,e,v⟩:=feed.second x mem idle _ cfg.fixed cfg.src
  obtain ⟨q,f,p,c,loc⟩:=openBusy (C:=C) (I:=I) (σ:=σ) front tail pc cfg h dr y e
  let A:=setBusy H i j k d
  have uu:TripleTable A V M m r w K:=⟨t.br,t.bw,t.aux,t.main,t.norm,t.size⟩
  let F₁:=front++frontAt front.length++issue++middle front.length
  have len:F₁.length=front.length+53:=by unfold F₁;rw [List.length_append,List.length_append,List.length_append];rfl
  obtain ⟨D,q',V',M',run,cost,tab,pub,patch,full,split,ext⟩:=
    update (x:=x) (C:=C) (I:=I) (σ:=σ) en input v cover big F₁ (jump front.length++tail)
      (pc.down (by rw [len];omega)) uu c loc room.long room.split (room.cap.down space)
  rw [len] at run
  have same:Run C I (front++block front.length++tail) (atPC σ A (front.length+53))
      (.step (atPC σ D (front.length+99))) q':=by
    simp only [F₁,block,List.append_assoc] at run ⊢;exact run
  have back:Tick C I (front++block front.length++tail) (atPC σ D (front.length+99))
      (.step (atPC σ D (front.length+1))) 1:=
    WordBootAuxCPU.jumpAt pc (WordBootCell.embedded front (block front.length) tail 99 (by change 99<100;decide))
  have pat:Patched H D x.val m:=⟨patch.first,patch.second,patch.other⟩
  have u:=room.all _ space
  exact ⟨D,_,V',M',.more g ((f.append same).append (.one back)),by omega,tab,pub,pat,ext,
    o.drop tr.after cfg.fixed.space (fun i mi=>size.down ((Packed.high en.legal en.reached).2 i mi))
      pat ext full split⟩

#print axioms write
end Rise
end Account
end Bias
end WordRAM.Native
