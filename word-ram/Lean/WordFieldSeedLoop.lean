import WordFieldSeedAdvance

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

theorem loop (front tail:List Code) (pc:Small b (front.length+47))
    (en:Enabled T sc u a) (input:WordSize.Axis.Integers sc u W)
    (cover:WordRoll.Covers dec (grand u)) (big:2*maxPrice u W≤K)
    (nreg:Probe.index σ 19=physical u.n)
    (room:Room b w K r limit price) (now:i+n=physical u.n)
    (stage:Stage H sc u a V M dec m r w K i n)
    (space:m+2*(pending a i n).length≤limit):
    let l:=m+2*(pending a i n).length
    ∃D q V' M',Run C I (front++block front.length++tail) (atPC σ H (front.length+1))
      (.step (atPC σ D (front.length+48))) q ∧
      q≤13+170*n+(pending a i n).length*price ∧
      Stage D sc u a V' M' dec l r w K (physical u.n) 0 ∧
      (∀t<m,V' t=V t ∧ M' t=M t) ∧ Kept H D := by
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
      ⟨t.br,t.bw,t.aux,t.main,t.norm,t.size⟩,stage.axis,⟨stage.active.tags,stage.active.offer⟩,
      ⟨stage.haveRows.send,stage.haveRows.price⟩⟩,fun _ _=>⟨rfl,rfl⟩,fun _ _ _ _ _ _ _=>rfl⟩
    omega
  | succ n ih=>
    obtain ⟨A,q,L,S,l,g,le,⟨ml,eq⟩,z,ext,k⟩:=advance (C:=C) (I:=I)
      front tail pc en input cover big nreg room (by omega) stage space
    obtain ⟨D,q',V',M',f,cost,s,h,d⟩:=ih (by omega) z (by omega)
    rw [eq] at s
    have charge:=(show (l-m)/2+(pending a (i+1) n).length=(pending a i (n+1)).length by omega)
    have cash:=congrArg (· * price) charge
    simp only [Nat.add_mul] at cash
    refine ⟨D,_,V',M',g.append f,by omega,s,?_,k.trans d⟩
    intro t mt
    obtain ⟨e,r⟩:=ext t mt
    obtain ⟨e',r'⟩:=h t (by omega)
    exact ⟨e'.trans e,r'.trans r⟩

theorem loadFrom (front tail:List Code) (pc:Small b (front.length+47))
    (en:Enabled T sc u a) (input:WordSize.Axis.Integers sc u W)
    (cover:WordRoll.Covers dec (grand u)) (big:2*maxPrice u W≤K)
    (nreg:Probe.index σ 19=physical u.n)
    (room:Room b w K r limit price)
    (cfg:ReadyFile H m) (tab:TripleTable H V M m r w K)
    (feed:Feed H sc u a V M dec m)
    (tips:∀k∈a.book.cs,Seen H sc u V M dec m (tip a.book k) 0 (a.book.p (tip a.book k)))
    (space:m+2*(Raw.plus a).length≤limit):
    let l:=m+2*(Raw.plus a).length
    ∃D q V' M',Run C I (front++block front.length++tail) (atPC σ H front.length)
      (.step (atPC σ D (front.length+48))) q ∧
      q≤14+170*physical u.n+(Raw.plus a).length*price ∧
      ReadyFile D l ∧ TripleTable D V' M' l r w K ∧ Ledger D sc u a V' M' dec l [] ∧
      (∀t<m,V' t=V t ∧ M' t=M t) ∧ Kept H D := by
  let A:=save H .old 0
  have c:=cfg.constants
  have start:Tick C I (front++block front.length++tail) (atPC σ H front.length)
      (.step (atPC σ A (front.length+1))) 1:=
    litAt (pc.down (by omega)) (WordBootCell.embedded front (block front.length) tail 0 (by change 0<48;decide))
      (c.fits (by decide))
  have st:Stage A sc u a V M dec m r w K 0 (physical u.n):=by
    refine ⟨⟨cfg.hit,cfg.blk,cfg.dig,⟨c.one,c.neg,c.space⟩⟩,
      ⟨tab.br,tab.bw,tab.aux,tab.main,tab.norm,tab.size⟩,ownEnv H .old (c.fits (by decide)),
      ⟨feed.tags,feed.offer⟩,⟨?_,tips⟩⟩
    intro i pos no
    have mi:=en.reached.authorized.1.state.mounted.st.armed.ready.live.live pos
    apply False.elim;apply no
    rw [pending,←List.range_eq_range']
    exact List.mem_filter.mpr ⟨List.mem_range.mpr ((Packed.high en.legal en.reached).2 _ mi),decide_eq_true pos⟩
  rw [←count en] at space
  obtain ⟨D,q,V',M',g,le,s,e,k⟩:=loop (C:=C) (I:=I) front tail pc en input cover big nreg room
      (Nat.zero_add _) st space
  rw [count en] at le s
  exact ⟨D,_,V',M',.more start g,by omega,s.cfg,s.tab,s.haveRows,e,k⟩
#print axioms loadFrom
end Seeds
end Account
end Bias
end WordRAM.Native
