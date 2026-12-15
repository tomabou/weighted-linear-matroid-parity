import WordFieldBirthBody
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


structure Stage (H:File b) (sc:Scalars P) (u:Input F P) (old a:Sheet F P)
    (V:Store) (M:Nat→Int) (dec:Coord→Option Nat) (m r w K i n:Nat):Prop where
  cfg:ReadyFile H m
  tab:TripleTable H V M m r w K
  axis:atReg H.env .old i
  active:Provider H sc u old a V M dec m
  haveRows:Ledger H sc u a V M dec m (pending old a i n)

theorem advance (front tail:List Code) (pc:Small b (front.length+99))
    (en:Enabled T sc u a) (input:WordSize.Axis.Integers sc u W)
    (cover:WordRoll.Covers dec (grand u)) (big:2*maxPrice u W≤K)
    (prior:Enabled T sc u old) (tr:Debit rd G a E bill)
    (nreg:Probe.index σ 19=capacityN u.n)
    (room:Room b w K r limit price) (now:i<capacityN u.n)
    (stage:Stage H sc u old a V M dec m r w K i (n+1))
    (space:m+2*(pending old a i (n+1)).length≤limit):
    ∃D q V' M' l,Run C I (front++block front.length++tail) (atPC σ H (front.length+1))
      (.step (atPC σ D (front.length+1))) q ∧
      q≤5600+(l-m)/2*price ∧ (m≤l ∧ l+2*(pending old a (i+1) n).length=m+2*(pending old a i (n+1)).length) ∧
      Stage D sc u old a V' M' dec l r w K (i+1) n ∧
      (∀t<m,V' t=V t ∧ M' t=M t) ∧ Shield old H D := by
  have size:Small b (capacityN u.n):=by rw [←nreg];exact (σ.ix (idx b 19)).isLt
  have sz:Small b m:=room.cap.down (by omega)
  have c:=stage.cfg.constants
  have act:=stage.active H V M m (Shield.refl old H) (Nat.le_refl _) sz (fun _ _=>⟨rfl,rfl⟩)
  obtain ⟨q,g,le⟩:=scan (C:=C) (I:=I) front tail pc c stage.axis nreg now tr act rfl
  let f:=decide (i∈Raw.birth old a)
  let B:=stepped H (capacityN u.n) i f
  have p:Published B i m:=by
    have sm:Fits b ((i:Int)+1):=size.down (by omega)
    have e:=ownEnv (save (save H .ti (capacityN u.n)) .tj (bit f)) .old sm
    exact ⟨⟨e,stage.cfg.hit,stage.cfg.blk,stage.cfg.dig⟩,⟨c.one,c.neg,c.space⟩⟩
  have t:=stage.tab
  have tab:TripleTable B V M m r w K:=⟨t.br,t.bw,t.aux,t.main,t.norm,t.size⟩
  have fixed:Shield old H B:=⟨fun _ _ _ _ _ _ _=>rfl,fun _ _=>rfl⟩
  have o:Ledger B sc u a V M dec m (pending old a i (n+1)):=⟨stage.haveRows.send,stage.haveRows.price⟩
  rw [Rise.next] at o space ⊢
  by_cases mem:i∈Raw.birth old a
  · rw [ite_eq_left mem] at o space g ⊢
    rw [List.length_cons] at space ⊢
    let x:a.line.desk.s.Sender:=⟨i,((member rd tr.after).mp mem).1⟩
    have feed:=stage.active B V M m fixed (Nat.le_refl _) sz (fun _ _=>⟨rfl,rfl⟩)
    obtain ⟨D,q',V',M',run,cost,u,pub,patch,ext,done⟩:=write (C:=C) (I:=I) (σ:=σ) (x:=x)
      front tail pc en input cover big tr room (by omega) size p tab feed mem o
    have keep:=fixed.trans (Shield.write prior size c.space patch ((member rd tr.after).mp mem).2)
    refine ⟨D,_,V',M',m+2,g.append run,?_,by omega,
      ⟨⟨pub.dst,pub.blk,pub.dig,pub.fixed⟩,u,pub.src,stage.active.push keep (by omega) ext,done⟩,
      ext,keep⟩
    rw [show (m+2-m)/2=1 by omega,Nat.one_mul];omega
  rw [ite_eq_right mem] at o space g ⊢
  exact ⟨B,q,V,M,m,g,by omega,by omega,⟨⟨p.dst,p.blk,p.dig,p.fixed⟩,tab,p.src,
    stage.active.push fixed (Nat.le_refl _) (fun _ _=>⟨rfl,rfl⟩),o⟩,fun _ _=>⟨rfl,rfl⟩,fixed⟩

#print axioms advance
end Rise
end Account
end Bias
end WordRAM.Native
