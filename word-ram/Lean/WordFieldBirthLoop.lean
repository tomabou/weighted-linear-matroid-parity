import WordFieldBirthAdvance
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

theorem loop (front tail:List Code) (pc:Small b (front.length+99))
    (en:Enabled T sc u a) (input:WordSize.Axis.Integers sc u W)
    (cover:WordRoll.Covers dec (grand u)) (big:2*maxPrice u W≤K)
    (prior:Enabled T sc u old) (tr:Debit rd G a E bill)
    (nreg:Probe.index σ 19=capacityN u.n)
    (room:Room b w K r limit price) (now:i+n=capacityN u.n)
    (stage:Stage H sc u old a V M dec m r w K i n)
    (space:m+2*(pending old a i n).length≤limit):
    let l:=m+2*(pending old a i n).length
    ∃D q V' M',Run C I (front++block front.length++tail) (atPC σ H (front.length+1))
      (.step (atPC σ D (front.length+100))) q ∧
      q≤13+5600*n+(pending old a i n).length*price ∧
      Stage D sc u old a V' M' dec l r w K (capacityN u.n) 0 ∧
      (∀t<m,V' t=V t ∧ M' t=M t) ∧ Shield old H D := by
  induction n generalizing H V M m i with
  | zero=>
    rw [Nat.add_zero] at now
    subst i
    have e:=head (C:=C) (I:=I) front tail pc stage.cfg.constants stage.axis nreg (Nat.le_refl _)
    rw [ite_eq_left rfl] at e
    have t:=stage.tab
    have c:=stage.cfg.constants
    have z:=stage.cfg
    refine ⟨_,_,V,M,e,?_,⟨⟨z.hit,z.blk,z.dig,⟨c.one,c.neg,c.space⟩⟩,
      ⟨t.br,t.bw,t.aux,t.main,t.norm,t.size⟩,stage.axis,stage.active.push ⟨fun _ _ _ _ _ _ _=>rfl,fun _ _=>rfl⟩ (Nat.le_refl _) (fun _ _=>⟨rfl,rfl⟩),
      ⟨stage.haveRows.send,stage.haveRows.price⟩⟩,fun _ _=>⟨rfl,rfl⟩,⟨fun _ _ _ _ _ _ _=>rfl,fun _ _=>rfl⟩⟩
    omega
  | succ n ih=>
    obtain ⟨A,q,L,S,l,g,le,⟨ml,eq⟩,z,ext,k⟩:=advance (C:=C) (I:=I)
      front tail pc en input cover big prior tr nreg room (by omega) stage space
    obtain ⟨D,q',V',M',f,cost,s,h,d⟩:=ih (by omega) z (by omega)
    rw [eq] at s
    have charge:=(show (l-m)/2+(pending old a (i+1) n).length=(pending old a i (n+1)).length by omega)
    have cash:=congrArg (· * price) charge
    simp only [Nat.add_mul] at cash
    refine ⟨D,_,V',M',g.append f,by omega,s,?_,k.trans d⟩
    intro t mt
    obtain ⟨e,r⟩:=ext t mt
    obtain ⟨e',r'⟩:=h t (by omega)
    exact ⟨e'.trans e,r'.trans r⟩

theorem loadFrom (front tail:List Code) (pc:Small b (front.length+99))
    (en:Enabled T sc u a) (input:WordSize.Axis.Integers sc u W)
    (cover:WordRoll.Covers dec (grand u)) (big:2*maxPrice u W≤K)
    (prior:Enabled T sc u old) (tr:Debit rd G a E bill)
    (nreg:Probe.index σ 19=capacityN u.n)
    (room:Room b w K r limit price)
    (cfg:ReadyFile H m) (tab:TripleTable H V M m r w K)
    (feed:Provider H sc u old a V M dec m)
    (rows:Ledger H sc u a V M dec m (Raw.birth old a))
    (space:m+2*(Raw.birth old a).length≤limit):
    let l:=m+2*(Raw.birth old a).length
    ∃D q V' M',Run C I (front++block front.length++tail) (atPC σ H front.length)
      (.step (atPC σ D (front.length+100))) q ∧
      q≤14+5600*capacityN u.n+(Raw.birth old a).length*price ∧
      ReadyFile D l ∧ TripleTable D V' M' l r w K ∧ Ledger D sc u a V' M' dec l [] ∧
      (∀t<m,V' t=V t ∧ M' t=M t) ∧ Shield old H D := by
  let A:=save H .old 0
  have c:=cfg.constants
  have start:Tick C I (front++block front.length++tail) (atPC σ H front.length)
      (.step (atPC σ A (front.length+1))) 1:=
    litAt (pc.down (by omega)) (WordBootCell.embedded front (block front.length) tail 0 (by change 0<100;decide))
      (c.fits (by decide))
  have st:Stage A sc u old a V M dec m r w K 0 (capacityN u.n):=by
    refine ⟨⟨cfg.hit,cfg.blk,cfg.dig,⟨c.one,c.neg,c.space⟩⟩,
      ⟨tab.br,tab.bw,tab.aux,tab.main,tab.norm,tab.size⟩,ownEnv H .old (c.fits (by decide)),
      feed.push ⟨fun _ _ _ _ _ _ _=>rfl,fun _ _=>rfl⟩ (Nat.le_refl _) (fun _ _=>⟨rfl,rfl⟩),⟨?_,rows.price⟩⟩
    intro i pos no
    have mi:=en.reached.authorized.1.state.mounted.st.armed.ready.live.live pos
    apply rows.send i pos;intro mem;apply no
    rw [pending,←List.range_eq_range']
    exact List.mem_filter.mpr ⟨List.mem_range.mpr ((Packed.high en.legal en.reached).2 _ mi),decide_eq_true mem⟩
  rw [←count old en] at space
  obtain ⟨D,q,V',M',g,le,s,e,k⟩:=loop (C:=C) (I:=I) front tail pc en input cover big prior tr nreg room
      (Nat.zero_add _) st space
  rw [count old en] at le s
  exact ⟨D,_,V',M',.more start g,by omega,s.cfg,s.tab,s.haveRows,e,⟨k.kept,k.plus⟩⟩
#print axioms loadFrom
end Rise
end Account
end Bias
end WordRAM.Native
