import WordFieldSeedBegin

namespace WordRAM.Native
open Ordinary WordGram ParityCode ParityPrice Lean.Grind WordPairMachine
  WordForest25 ForestLine.Executable WordRelative WordRelative.Signed
open PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordOrbit WordRelative.Source WordRadixTrace WordTags 
open PortController (grand)
set_option maxHeartbeats 330000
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

namespace Seeds
open Low32 (Const)
open Low32.Ingest (bit)
open Low32.Chrono (Present)
open Low32.Chrono.Tint (Model)
open WordBootGate (save captureAt ownEnv)
open WordBootWeightInit (litAt)
open WordBootWeightAbs (compAt)
open WordWide (lit)
open PortBill (physical)
open Reentry (ReadyFile)
variable {N p price:Nat} {front tail:List Code}

variable {limit:Nat}
structure Room (b w K r limit price:Nat):Prop where
  full:RoomFor b 3 1 K w 1 1
  split:RoomFor b 1 1 K w 2 2
  cap:Small b limit
  tariff:∀j,j+2≤limit→fee r w j≤price

theorem advance (front tail:List Code) (pc:Small b (front.length+47))
    (en:Enabled T sc u a) (input:WordSize.Axis.Integers sc u W)
    (cover:WordRoll.Covers dec (grand u)) (big:2*maxPrice u W≤K)
    (nreg:Probe.index σ 19=physical u.n)
    (room:Room b w K r limit price) (now:i<physical u.n)
    (stage:Stage H sc u a V M dec m r w K i (n+1))
    (space:m+2*(pending a i (n+1)).length≤limit):
    ∃D q V' M' l,Run C I (front++block front.length++tail) (atPC σ H (front.length+1))
      (.step (atPC σ D (front.length+1))) q ∧
      q≤170+(l-m)/2*price ∧ (m≤l ∧ l+2*(pending a (i+1) n).length=m+2*(pending a i (n+1)).length) ∧
      Stage D sc u a V' M' dec l r w K (i+1) n ∧
      (∀t<m,V' t=V t ∧ M' t=M t) ∧ Kept H D := by
  have ready:=en.reached.authorized.1
  have size:Small b (physical u.n):=by rw [←nreg];exact (σ.ix (idx b 19)).isLt
  obtain ⟨q,g,le⟩:=scan (C:=C) (I:=I) front tail pc stage.cfg.constants stage.axis nreg now ready stage.active.tags
  let B:=stepped H (physical u.n) i (decide (role a i=.plus))
  obtain ⟨p,t,s,o⟩:=stage.stepped (size.down now) (physical u.n)
  rw [Seeds.next] at o space ⊢
  by_cases pos:role a i=.plus
  · rw [ite_eq_left pos] at o space g ⊢
    rw [List.length_cons] at space ⊢
    let x:a.line.desk.s.Sender:=⟨i,pos⟩
    obtain ⟨j,k,e,d,v⟩:=s.offer x
    obtain ⟨f,c,l⟩:=beginAt (C:=C) (I:=I) (σ:=σ) front tail pc p e d v.left v.origin
    let A:=beginRow B j k
    have uu:TripleTable A V M m r w K:=⟨t.br,t.bw,t.aux,t.main,t.norm,t.size⟩
    have z:Ledger A sc u a V M dec m (x.val::pending a (i+1) n):=⟨o.send,o.price⟩
    have len:(front++top front.length).length=front.length+9:=by rw [List.length_append];rfl
    obtain ⟨D,q',V',M',run,cost,tab,pub,patch,ext,done⟩:=
      z.updateAt (C:=C) (I:=I) (σ:=σ) en input v cover big (front++top front.length) (jump front.length++tail)
        (pc.down (by rw [len];omega)) uu c l room.full room.split (room.cap.down (by omega)) ready size
    rw [len] at run
    simp only [List.append_assoc] at run
    have same:Run C I (front++block front.length++tail) (atPC σ A (front.length+9)) (.step (atPC σ D (front.length+47))) q':=by
      simp only [block,List.append_assoc]
      exact run
    have back:Tick C I (front++block front.length++tail) (atPC σ D (front.length+47))
        (.step (atPC σ D (front.length+1))) 1:=
      WordBootAuxCPU.jumpAt pc (WordBootCell.embedded front (block front.length) tail 47 (by change 47<48;decide))
    have vv:Feed A sc u a V M dec m:=⟨s.tags,s.offer⟩
    have upper:=room.tariff m (by omega)
    refine ⟨D,_,V',M',m+2,((g.append f).append same).append (.one back),?_,?_,
      ⟨⟨pub.dst,pub.blk,pub.dig,pub.fixed⟩,tab,pub.src,vv.push en patch ext pub.fixed.space size,done⟩,
      ext,?_⟩
    · rw [show (m+2-m)/2=1 by omega,Nat.one_mul];omega
    · omega
    exact Kept.patched (H:=A) patch
  rw [ite_eq_right pos] at o space g ⊢
  refine ⟨B,q,V,M,m,g,?_,by omega,⟨⟨p.dst,p.blk,p.dig,p.fixed⟩,t,p.src,s,o⟩,fun _ _=>⟨rfl,rfl⟩,?_⟩
  · omega
  exact fun _ _ _ _ _ _ _=>rfl

#print axioms advance
end Seeds
end Account
end Bias
end WordRAM.Native
