import WordAuditBindLookup
import WordCPUFork
-- WordAuditBindCut.lean
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open ParityPriceRead (Enc)
open WordRAM
open WordGram (Terms combination)
variable {m k j i r w b v:Nat} {mem:Mem b} {ρ:Env b}

namespace Foreign.Exact.Walk

open WordRAM.Native WordRAM.Ordinary
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:ParityPrice.Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}



open WordAudit.Foreign.Exact.Merge
open WordAudit.Foreign.Exact.Bisect (Desk target update locate parts)

structure Frame (σ τ:State b f):Prop where
  keep:∀i,Small b i→(i<6∨10<i)→index τ i=index σ i
  data:τ.data=σ.data
  out:τ.out=σ.out
theorem Stay.forget (s:Stay σ τ):Frame σ τ:=
  ⟨fun i si h=>s.keep i si (by omega) (by omega),s.data,s.out⟩
theorem Frame.trans {υ:State b f} (s:Frame σ τ) (d:Frame τ υ):Frame σ υ:=
  ⟨fun i si h=>(d.keep _ si h).trans (s.keep i si h),d.data.trans s.data,d.out.trans s.out⟩
theorem Frame.move (σ:State b f) (n:Nat) (si:Small b i) (e:6≤i ∧ i≤10):
    Frame σ (set σ i n):=⟨fun _ s x=>Probe.set_index s si (by omega),rfl,rfl⟩

def code (pc stop:Nat):List Code:=half pc++[
    .capture .outer (.ptr 6),.branch .zero line (pc+12),
    .ordinary (.mov (.reg 8) (.reg 6)),.ordinary (.jump pc),
    .ordinary (.mov (.reg 7) (.reg 6)),.ordinary (.jump pc),
    .ordinary (.mov (.reg 6) (.ptr 6)),.ordinary (.jump stop)]

theorem first (L:Lines b pc (code pc stop) prog):Lines b pc (half pc) prog:=by
  have cap:Small b (pc+16):=L.cap
  refine ⟨cap.down (show pc+8≤pc+16 by omega),?_⟩
  intro i hi
  change i<8 at hi
  rw [L.line i (show i<16 by omega)]
  have e:i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6∨i=7:=by omega
  rcases e with e|e|e|e|e|e|e|e <;>subst i <;>rfl

theorem leaf (L:Lines b pc (code pc stop) prog) (atPc:σ.pc.val=pc+14) (fin:Small b stop)
    (large:Small b 6) (read:labelAt σ (.ptr 6)=i) :
    ∃t,Run C I prog ⟨σ,H⟩ (.step ⟨t,H⟩) 2 ∧ t.pc.val=stop ∧ index t 6=i ∧ Frame σ t := by
  let s:=set σ 6 (labelAt σ (.ptr 6))
  have cap:Small b (pc+16):=L.cap
  have p9:s.pc.val=pc+15:=setpc atPc (cap.down (by omega))
  have e:=Frame.move σ (labelAt σ (.ptr 6)) large (by decide)
  refine ⟨go s stop,.more (L.issue (i:=14) (op:=.mov (.reg 6) (.ptr 6)) (τ:=s)
    (show 14<16 by decide) atPc rfl rfl) (.one (L.issue (i:=15) (op:=.jump stop)
    (show 15<16 by decide) p9 rfl rfl)),idx_eq fin,?_,⟨e.keep,e.data,e.out⟩⟩
  exact (set_ok (σ:=σ) (i:=6) (show Small b (labelAt σ (.ptr 6)) from (σ.ix _).isLt)).trans read

theorem decideAt (L:Lines b pc (code pc stop) prog) (atPc:σ.pc.val=pc+8)
    (pre:Ready sc u x.pre) (mj:j∈x.book.cs)
    (eq:Desk sc u x k j H name tag mapping c g top m r w V)
    (src:Bids (grand u) sc x δ j tag) (mi:i∈chosen x j) (li:labelAt σ (.ptr 6)=name i) :
    ∃τ t,Run C I prog ⟨σ,H⟩
      (.step ⟨τ,update H (name i)⟩) t ∧
      τ.pc.val=pc ∧
      index τ 7=(if key (grand u) tag i≤target sc u x k j then index σ 6 else index σ 7) ∧
      index τ 8=(if key (grand u) tag i≤target sc u x k j then index σ 8 else index σ 6) ∧
      Frame σ τ ∧ t≤14+96*grand u := by
  have cap:Small b (pc+16):=L.cap
  let Y:=update H (name i)
  have mv:WordRAM.Native.Tick C I prog ⟨σ,H⟩ (.step ⟨next σ,Y⟩) 3:=by
    unfold WordRAM.Native.Tick WordRAM.Native.fetch
    rw [atPc,L.line _ (show 8<16 by decide)]
    have e:=Do.capture (C:=C) (I:=I) (σ:=σ) (H:=H) .outer (.ptr 6)
    rw [li] at e
    exact e
  have axis:Small b (name i):=eq.store.bound.down (Nat.le_of_lt (eq.store.ages.lt _
    (List.mem_filter.mp mi).1))
  have reg:Registers Y.env (name i) c g:=
    ⟨eq.one,eq.two,eq.three,eq.minus,by simp [Y,Bisect.update,atReg,WordRAM.bind,decode (nat_fits axis)],
      eq.slot,eq.parent,eq.four⟩
  obtain ⟨z,t,ev,_,fee,result,_⟩:=scan_exact pre mj eq.store eq.layout src mi reg eq.count
  have branch:=Do.branch (C:=C) (I:=I) (σ:=next σ) (H:=Y) (target:=pc+12) Eval.zero ev
  unfold WordRAM.Native.chosen at branch
  have flip:z≤0 ↔ key (grand u) tag i≤target sc u x k j:=by simpa [Merge.key,Bisect.target] using zero_gate _ _ result
  simp [flip] at branch
  have pos:(next σ).pc.val=pc+9:=nextpc atPc (cap.down (by omega))
  have pos':(next (next σ)).pc.val=pc+10:=nextpc pos (cap.down (by omega))

  have lit:Small b 10:=by
    have q:Small b (pc+16):=cap
    exact q.down (by omega)
  have sent:WordRAM.Native.Tick C I prog ⟨next σ,Y⟩
      (.step ⟨if key (grand u) tag i≤target sc u x k j then go (next σ) (pc+12)
        else next (next σ),Y⟩) (1+t+4):=by
    unfold WordRAM.Native.Tick WordRAM.Native.fetch
    rw [pos,L.line _ (show 9<16 by decide)]
    exact branch
  by_cases e:key (grand u) tag i≤target sc u x k j
  · rw [ite_eq_left e] at sent
    let ξ:=go (next σ) (pc+12)
    let v:=set ξ 7 (index ξ 6)
    have p12:ξ.pc.val=pc+12:=idx_eq (cap.down (by omega))
    have p13:v.pc.val=pc+13:=setpc p12 (cap.down (by omega))
    have fin:Run C I prog ⟨ξ,Y⟩ (.step ⟨go v pc,Y⟩) 2:=
      .more (L.issue (i:=12) (op:=.mov (.reg 7) (.reg 6)) (τ:=v) (show 12<16 by decide) p12 rfl rfl)
        (.one (L.issue (i:=13) (op:=.jump pc) (show 13<16 by decide) p13 rfl rfl))
    have s7:Small b 7:=lit.down (by decide)
    have fr:=Frame.move ξ (index ξ 6) s7 (by decide)
    refine ⟨_,_,.more mv (.more sent fin),idx_eq (cap.down (by omega)),?_,?_,⟨fr.keep,fr.data,fr.out⟩,by omega⟩
    · rw [ite_eq_left e];exact set_ok (show Small b (index ξ 6) from (ξ.ix _).isLt)
    · rw [ite_eq_left e];exact Probe.set_index (lit.down (by decide)) s7 (by decide)
  rw [ite_eq_right e] at sent
  let ξ:=next (next σ)
  let v:=set ξ 8 (index ξ 6)
  have p11:v.pc.val=pc+11:=setpc pos' (cap.down (by omega))
  have fin:Run C I prog ⟨ξ,Y⟩ (.step ⟨go v pc,Y⟩) 2:=
    .more (L.issue (i:=10) (op:=.mov (.reg 8) (.reg 6)) (τ:=v) (show 10<16 by decide) pos' rfl rfl)
      (.one (L.issue (i:=11) (op:=.jump pc) (show 11<16 by decide) p11 rfl rfl))
  have s8:Small b 8:=lit.down (by decide)
  have fr:=Frame.move ξ (index ξ 6) s8 (by decide)
  refine ⟨_,_,.more mv (.more sent fin),idx_eq (cap.down (by omega)),?_,?_,⟨fr.keep,fr.data,fr.out⟩,by omega⟩
  · rw [ite_eq_right e];exact Probe.set_index (lit.down (by decide)) s8 (by decide)
  · rw [ite_eq_right e];exact set_ok (show Small b (index ξ 6) from (ξ.ix _).isLt)

#print axioms decideAt
end Foreign.Exact.Walk
end WordAudit
-- WordAuditBindHalf.lean
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open ParityPriceRead (Enc)
open WordRAM
open WordGram (Terms combination)
variable {m k j i r w b v:Nat} {mem:Mem b} {ρ:Env b}

namespace Foreign.Exact.Walk

open WordRAM.Native WordRAM.Ordinary
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:ParityPrice.Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}



open WordAudit.Foreign.Exact.Merge
open WordAudit.Foreign.Exact.Bisect (Desk target update locate parts)

theorem found (L:Lines b pc (code pc stop) prog) (atPc:σ.pc.val=pc) (fin:Small b stop)
    (pre:Ready sc u x.pre) (mj:j∈x.book.cs)
    (eq:Desk sc u x k j H name tag mapping c g top m r w V)
    (src:Bids (grand u) sc x δ j tag) (d:Nat)
    (left:index σ 7=q) (right:index σ 8=q+xs.length)
    (lo:10<q) (hi:Small b (q+xs.length)) (cells:Loaded σ q name xs)
    (size:xs.length=2^d) (subset:xs⊆chosen x j)
    (order:xs.Pairwise (fun p q=>key (grand u) tag p≤key (grand u) tag q))
    (win:v∈xs) (same:key (grand u) tag v=target sc u x k j)
    (uniq:∀a∈chosen x j,key (grand u) tag a=key (grand u) tag v→a=v) :
    ∃τ Y cost,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) cost ∧ τ.pc.val=stop ∧ index τ 6=name v ∧
      Desk sc u x k j Y name tag mapping c g top m r w V ∧
      Frame σ τ ∧ cost≤5+5*xs.length+d*(18+96*grand u) := by
  induction d generalizing σ H q xs with
  | zero=>
    obtain ⟨s,cost,ini,pos,head,clean,fee⟩:=splitHalf (I:=I) (C:=C) (H:=H) (first L) atPc 0 left
      (by rw [←size];exact right) (hi.down (by omega)) (L.cap.down (show pc+14≤pc+16 by omega))
    have small:xs.length≤1:=by omega
    have top:xs[0]?=some v:=by
      cases xs with
      | nil=>simp at win
      | cons x tail=>
        have h:tail=[]:=List.eq_nil_of_length_eq_zero (by simpa using small)
        simp [h] at win
        simp [win]
    have read:labelAt s (.ptr 6)=name v:=by
      rw [value,head,clean.forget.keep _ (hi.down (by omega)) (by omega)]
      exact cells 0 _ top
    obtain ⟨τ,last,p,h6',e⟩:=leaf (C:=C) (I:=I) (H:=H) L (by simpa using pos) fin (hi.down (by omega)) read
    exact ⟨τ,H,_,ini.append last,p,h6',eq,clean.forget.trans e,by omega⟩
  | succ d ih=>
    obtain ⟨w₀,cost₀,ini,pos,hd,clean₀,F⟩:=splitHalf (I:=I) (C:=C) (H:=H) (first L) atPc (d+1) left
      (by rw [←size];exact right) (hi.down (by omega)) (L.cap.down (show pc+14≤pc+16 by omega))
    rw [←size] at hd F
    have low:index w₀ 7=q:=(clean₀.keep _ (hi.down (by omega)) (by decide) (by decide)).trans left
    have high:index w₀ 8=q+xs.length:=(clean₀.keep _ (hi.down (by omega)) (by decide) (by decide)).trans right
    have many:2≤xs.length:=by rw [size,Nat.pow_succ];have:=Nat.two_pow_pos d;omega
    let a:=xs.length/2
    have a0:0<a:=by unfold a;omega
    have a1:a<xs.length:=by unfold a;omega
    let mid:=xs[a]
    have h:xs[a]?=some mid:=List.getElem?_eq_getElem a1
    have mi:mid∈chosen x j:=subset (List.mem_of_getElem? h)
    have branch:=locate (key (grand u) tag) _ h order win same
    have read:labelAt w₀ (.ptr 6)=name mid:=by
      rw [value,hd,clean₀.forget.keep _ (hi.down (by omega)) (by omega)]
      exact cells a _ h
    obtain ⟨s,t,body,p,u₇,u₈,e₀,fee⟩:=decideAt (C:=C) (I:=I) L (by simpa using pos) pre mj eq src mi read
    rw [hd,low] at u₇
    rw [hd,high] at u₈
    have init:=ini.append body
    have e:=clean₀.forget.trans e₀
    have keep:Loaded s q name xs:=by
      intro d i hit
      have lt:d<xs.length:=(List.getElem?_eq_some_iff.mp hit).choose
      rw [e.keep _ (hi.down (by omega)) (by omega)]
      exact cells _ _ hit
    have use:=parts keep a
    have split:=(List.pairwise_append.mp (show (xs.take a++xs.drop a).Pairwise
      (fun p q=>key (grand u) tag p≤key (grand u) tag q) by rw [List.take_append_drop];exact order))
    rw [Nat.pow_succ] at size
    rw [Nat.succ_mul d]
    have lx:(xs.take a).length=a:=by rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt a1)]
    have ly:(xs.drop a).length=xs.length-a:=List.length_drop
    by_cases yes:key (grand u) tag mid≤target sc u x k j
    · rw [ite_eq_left yes] at u₇ u₈
      have mem:v∈xs.drop a:=by
        rcases branch.1 yes with b|⟨same',b⟩
        · exact b
        rw [uniq mid mi same'] at b
        exact b
      obtain ⟨τ,Y,cost,run,pc',out,after,clean,pay⟩:=
        ih p (eq.updateAt _) (q:=q+a) (xs:=xs.drop a)
          u₇ (by rw [ly];unfold a at *;omega) (by omega)
          (hi.down (by omega)) use.2 (by unfold a at *;omega)
          (fun _ mem=>subset (List.mem_of_mem_drop mem)) split.2.1 mem
      exact ⟨τ,Y,_,init.append run,pc',out,after,e.trans clean,by unfold a at *;omega⟩
    rw [ite_eq_right yes] at u₇ u₈
    obtain ⟨τ,Y,cost,run,pc',out,after,clean,pay⟩:=
      ih p (eq.updateAt _) (q:=q) (xs:=xs.take a)
        u₇ (by rw [lx];exact u₈) lo
        (hi.down (by omega)) use.1 (by unfold a at *;omega)
        (fun _ mem=>subset (List.mem_of_mem_take mem)) split.1 (branch.2 yes)
    exact ⟨τ,Y,_,init.append run,pc',out,after,e.trans clean,by unfold a at *;omega⟩


open PortChart.Exit.Doorway (Sites)
theorem selected_many (L:Lines b pc (code pc stop) prog) (atPc:σ.pc.val=pc) (fin:Small b stop)
    (pre:Ready sc u x.pre) (axis:x.pre.line.desk.shelf.axes=x.line.desk.shelf.axes)
    (sites:Sites pre.state k) (child:Child x.book j k)
    (sel:grand u+j∈(qtile u x k).units)
    (off:x.book.sets j (x.pre.line.desk.s.entry (x.book.stalk k))=false)
    (eq:Desk sc u x k j H name tag mapping c g top m r w V)
    (src:Bids (grand u) sc x δ j tag) (d:Nat)
    (sameSet:∀i,i∈xs ↔ i∈chosen x j) (size:xs.length=2^d)
    (left:index σ 7=q) (right:index σ 8=q+xs.length) (lo:10<q) (hi:Small b (q+xs.length))
    (cells:Loaded σ q name (sort (compareBy (key (grand u) tag)) d xs).1) :
    ∃τ Y cost,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) cost ∧ τ.pc.val=stop ∧
      index τ 6=name ((qtile u x k).port (grand u+j)) ∧
      Desk sc u x k j Y name tag mapping c g top m r w V ∧
      Frame σ τ ∧ cost≤5+5*xs.length+d*(18+96*grand u) := by
  obtain ⟨mem,same⟩:=digested pre axis sites child sel off src
  obtain ⟨perm,order,_⟩:=orderBy (key (grand u) tag) d xs (Nat.le_of_eq size)
  rw [←perm.length_eq] at right hi size ⊢
  exact found (xs:=(sort (compareBy (key (grand u) tag)) d xs).1) L atPc fin pre child.key eq src d left right lo
    hi cells size (fun ⦃i⦄ mi=>(sameSet i).mp (perm.subset mi)) order
    (perm.mem_iff.mpr ((sameSet _).mpr mem)) same (fun _ a h=>distinguish pre sites child src a mem h)


#print axioms selected_many
end Foreign.Exact.Walk
end WordAudit
-- WordAuditBindHalfDeck.lean
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open ParityPriceRead (Enc)
open WordRAM
open WordGram (Terms combination)
variable {m k j i r w b v:Nat} {mem:Mem b} {ρ:Env b}

namespace Foreign.Exact.Walk

open WordRAM.Native WordRAM.Ordinary
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:ParityPrice.Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}



open WordAudit.Foreign.Exact.Merge
open WordAudit.Foreign.Exact.Bisect (Desk target update locate parts)

variable {cursor worker hook p:Nat}
open PortChart.Exit.Doorway (Sites)

def link (pc:Nat):List Code:=[.ordinary (.mov (.reg 8) (.reg 17))] ++ Bisect.link pc
structure Host (b start worker hook pc stop:Nat) (prog:List Code) : Prop where
  sorting:Agenda.Program b start hook worker prog
  bridge:Lines b hook (link pc) prog
  find:Lines b pc (code pc stop) prog
  endok:Small b stop

structure ReadyDeck (σ:State b f) (start cursor p q base g n d:Nat) (name:Nat→Nat)
    (xs:List Nat) : Prop where
  prepare:Agenda.Tape σ start cursor (Agenda.agenda d p q xs.length)
  region:Agenda.Area b (cursor+(Agenda.agenda d p q xs.length).length) p q xs.length
  fresh:Loaded σ (Agenda.seed d p q) name xs
  left:17<p
  right:17<q
  row:index σ 13=q
  last:index σ 17=q+xs.length
  parent:index σ 14=g
  count:index σ 15=n

theorem ReadyDeck.after (h:ReadyDeck σ start cursor p q base g n d name xs)
    (e:Agenda.Frame σ τ p q xs.length) :
    index τ 13=q ∧ index τ 17=q+xs.length ∧ index τ 14=g ∧ index τ 15=n := by
  have l:=h.left
  have r:=h.right
  have large:=h.region.hi
  refine ⟨?_,?_,?_,?_⟩
  all_goals rw [e.keep _ (large.down (by omega)) (by omega) (by omega) (by omega)]
  · exact h.row
  · exact h.last
  · exact h.parent
  · exact h.count

theorem kept (lo:10<q) (hi:Small b (q+xs.length)) (src:Loaded σ q name xs) (e:Frame σ τ) :
    Loaded τ q name xs := by
  intro d i hit
  have lt:d<xs.length:=(List.getElem?_eq_some_iff.mp hit).choose
  rw [e.keep _ (hi.down (by omega)) (by omega)]
  exact src _ _ hit

theorem compose (e:Agenda.Frame σ τ p q n) {s:State b f} (m:Frame τ s) :
    Agenda.Frame σ s p q n :=
  ⟨fun _ h z a b=>(m.keep _ h (by omega)).trans (e.keep _ h z a b),
    m.data.trans e.data,m.out.trans e.out⟩
def fee (G r w d n:Nat) :=
  Agenda.sortCharge r w d n + 15 + 5*n + d*(18+96*G)
theorem release_many (L:Host b start worker hook pc stop prog)
    (pre:Ready sc u x.pre) (axis:x.pre.line.desk.shelf.axes=x.line.desk.shelf.axes)
    (sites:Sites pre.state k) (child:Child x.book j k)
    (sel:grand u+j∈(qtile u x k).units)
    (off:x.book.sets j (x.pre.line.desk.s.entry (x.book.stalk k))=false)
    (src:Bids (grand u) sc x δ j tag) (sameSet:∀i,i∈xs ↔ i∈chosen x j) (size:xs.length=2^d)
    (deck:ReadyDeck σ start cursor p q base g (grand u) d name xs)
    (eq:Equipped x j H name tag mapping c top m r w (grand u) V H.aux)
    (layout:Layout sc u x k j H.aux mapping r w c g) :
    ∃τ Y cost,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) cost ∧ τ.pc.val=stop ∧
      index τ 6=name ((qtile u x k).port (grand u+j)) ∧
      Desk sc u x k j Y name tag mapping c g top m r w V ∧
      Agenda.Frame σ τ p q xs.length ∧
      cost≤fee (grand u) r w d xs.length := by
  obtain ⟨s,X,cost,run,atHook,loaded,state,post,pay⟩:=
    Agenda.ordered (C:=C) (I:=I) L.sorting src d deck.prepare deck.region eq deck.fresh (Nat.le_of_eq size)
      (fun i e=>(sameSet i).mp e)
  obtain ⟨row,u17,parent,n⟩:=deck.after post
  have lo:10<q:=by have:=deck.right;omega
  have large:Small b 17:=deck.region.hi.down (by have:=deck.right;omega)
  let U:List Code:=[.ordinary (.mov (.reg 8) (.reg 17))]
  obtain ⟨prelude,link⟩:=Notify.segments (A:=U) L.bridge
  let s':=set s 8 (index s 17)
  have first:WordRAM.Native.Tick C I prog ⟨s,X⟩ (.step ⟨s',X⟩) 1:=
    prelude.issue (i:=0) (op:=.mov (.reg 8) (.reg 17)) (show 0<1 by decide) atHook rfl rfl
  have atLink:s'.pc.val=hook+1:=setpc atHook prelude.cap
  have sit:Frame s s':=Frame.move s _ (large.down (by decide)) (by decide)
  have ϕ:∀ i,10<i→i≤17→index s' i=index s i:=fun i u v=>sit.keep i (large.down v) (.inr u)
  obtain ⟨t,A,mid,atB,h7,ready,rest⟩:=
    Bisect.link_run (C:=C) (I:=I) link atLink (L.find.cap.down (by omega)) state layout
      (large.down (by decide)) ((ϕ 13 (by decide) (by decide)).trans row)
      ((ϕ 14 (by decide) (by decide)).trans parent) ((ϕ 15 (by decide) (by decide)).trans n)
  have clean:Frame s t:=sit.trans ⟨fun _ e a=>rest.keep _ e (by omega) (by omega),rest.data,rest.out⟩
  have h8:index t 8=q+xs.length:=(rest.keep 8 (large.down (by decide)) (by decide) (by decide)).trans
    ((set_ok (σ:=s) (i:=8) (inside s 17)).trans u17)
  have high:=deck.region.hi
  have len:=(orderBy (key (grand u) tag) d xs (Nat.le_of_eq size)).1.length_eq
  obtain ⟨τ,Y,bill,last,atStop,h6,close,final,paid⟩:=
    selected_many (C:=C) (I:=I) L.find atB L.endok pre axis sites child sel off ready src d sameSet size
      h7 h8 lo high (kept lo (by rw [len];exact high) loaded clean)
  exact ⟨τ,Y,_,(run.append (.more first mid)).append last,atStop,h6,close,compose post (clean.trans final),
    by unfold fee;omega⟩



#print axioms release_many
end Foreign.Exact.Walk
end WordAudit
-- WordAuditBindSwift.lean
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open ParityPriceRead (Enc)
open WordRAM
open WordGram (Terms combination)
variable {m k j i r w b v:Nat} {mem:Mem b} {ρ:Env b}

namespace Foreign.Exact.Notify
open WordAudit.Foreign.Exact.Merge
open WordRAM.Native WordRAM.Ordinary
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:ParityPrice.Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}


open PortChart.Exit.Doorway (Sites)
open PortEpoch.Physical.Sparse (bitReal)

variable {miss e:Nat}

open FiveIndexCost (depth)
variable {cursor worker hook posA p:Nat}

def moduleAtD (pc stop miss:Nat) :=
  route (pc+9) stop miss ++
  (Agenda.reader (pc+36) (pc+21) ++
  (Merge.code (pc+21) (pc+9) ++ (Walk.link (pc+42) ++ Walk.code (pc+42) stop)))

theorem module_sizeD (pc stop miss:Nat) : (moduleAtD pc stop miss).length=58:=rfl

theorem assemblyD (L:Lines b pc (moduleAtD pc stop miss) prog) (finish:Small b stop) :
    Lines b pc (route (pc+9) stop miss) prog ∧
    Walk.Host b (pc+9) (pc+21) (pc+36) (pc+42) stop prog := by
  unfold moduleAtD at L
  obtain ⟨first,tail⟩:=segments L
  obtain ⟨read,tail⟩:=segments tail
  obtain ⟨merge,tail⟩:=segments tail
  obtain ⟨bridge,seek⟩:=segments tail
  have lim:Small b (pc+58):=L.cap
  exact ⟨first,⟨read,merge,lim.down (by omega)⟩,bridge,seek,finish⟩

def priceD (G r w d n:Nat) := 33+28*G+Walk.fee G r w d n

structure WideD (sc:Scalars P) (u:Input F P) (x:Sheet F P) (k j:Nat) (σ:State b f)
    (H:File b) (name:Nat→Nat) (tag:Nat→Nat→Int) (mapping:Coord→Option Nat)
    (c g top m r w pc cursor p q base d:Nat) (V:Store) (xs:List Nat) : Prop where
  init:σ.pc.val=pc
  large:Small b 16
  entryAt:index σ 16=name (entry x k)
  deck:Walk.ReadyDeck (go σ (pc+9)) (pc+9) cursor p q base g (grand u) d name xs
  eq:Equipped x j H name tag mapping c top m r w (grand u) V H.aux
  masks:Layout sc u x k j H.aux mapping r w c g
  active:Panel sc u x k j H.aux c g (name (entry x k))

theorem broadcastD (L:Lines b pc (moduleAtD pc stop miss) prog) (finish:Small b stop) (absent:Small b miss)
    (pre:Ready sc u x.pre) (axis:x.pre.line.desk.shelf.axes=x.line.desk.shelf.axes)
    (sites:Sites pre.state k) (child:Child x.book j k)
    (src:Bids (grand u) sc x δ j tag) (sameSet:∀i,i∈xs ↔ i∈chosen x j) (size:xs.length=2^d)
    (state:WideD sc u x k j σ H name tag mapping c g top m r w pc cursor p q base d V xs) :
    ∃τ Y cost,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) cost ∧
      Answer τ stop miss (if grand u+j∈(qtile u x k).units
        then some (name ((qtile u x k).port (grand u+j))) else none) ∧
      Agenda.Frame σ τ p q xs.length ∧
      cost≤priceD (grand u) r w d xs.length := by
  obtain ⟨initial,rest⟩:=assemblyD L finish
  have parent:index σ 14=g:=state.deck.parent
  have count:index σ 15=grand u:=state.deck.count
  obtain ⟨cost,run,e,fee⟩:=route_run (C:=C) (I:=I) initial state.init state.large
    parent count state.entryAt state.eq pre sites state.active
  have act:=activate pre sites child
  unfold splitAt at run
  unfold priceD
  by_cases hit:grand u+j∈(qtile u x k).units
  · rw [ite_eq_left hit]
    rw [ite_eq_left (act.mpr hit)] at run
    by_cases gate:x.book.sets j (entry x k)=true
    · rw [ite_eq_left gate] at run
      have winner:entry x k=(qtile u x k).port (grand u+j):=by
        apply (sites.choose (δ:=δ) child hit).mp
        unfold Doorway.opens
        exact (ite_eq_left gate).mpr rfl
      have output:index (set σ 6 (index σ 16)) 6=name ((qtile u x k).port (grand u+j)):=by
        rw [set_ok (inside σ 16),state.entryAt,winner]
      have clean:=Bisect.Frame.move σ (state.large.down (by decide : 6≤16)) (.inl rfl) (index σ 16)
      refine ⟨_,_,_,run,⟨idx_eq finish,output⟩,⟨?_,clean.data,clean.out⟩,by omega⟩
      intro i si scratch _ _
      exact clean.keep _ si (by omega) (by omega)
    rw [ite_eq_right gate] at run
    obtain ⟨τ,Y,t,go',pc',out,_,frame,cap⟩:=
      Walk.release_many (C:=C) (I:=I) rest pre axis sites child hit (Bool.eq_false_iff.mpr gate) src
        sameSet size state.deck e state.masks
    exact ⟨τ,Y,_,run.append go',⟨pc',out⟩,⟨frame.keep,frame.data,frame.out⟩,by omega⟩
  rw [ite_eq_right hit]
  rw [ite_eq_right (fun h=>hit (act.mp h))] at run
  exact ⟨_,_,_,run,idx_eq absent,⟨fun _ _ _ _ _=>rfl,rfl,rfl⟩,by omega⟩



#print axioms broadcastD
end Foreign.Exact.Notify
end WordAudit
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open ParityPriceRead (Enc)
open WordRAM
open WordGram (Terms combination)
variable {m k j i r w b v:Nat} {mem:Mem b} {ρ:Env b}

namespace Foreign.Exact.Select
open WordAudit.Foreign.Exact.Merge
open WordRAM.Native WordRAM.Ordinary
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:ParityPrice.Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}


open WordOrbit.Address (axes)

open WordAudit.Anchor (Pinned matrix bid)
open WordOrbit.Raw (LowBank)
open PortChart.Exit.Doorway (Sites)
open FiveIndexCost (depth)
variable {buf:Nat→Nat→Int} {Y:File b} {cursor p miss front:Nat}

structure ShapeD (σ:State b f) (cursor p q base g n d len:Nat) : Prop where
  prepare:Agenda.Raw σ cursor (Agenda.agenda d p q len)
  limit:index σ 12=cursor+(Agenda.agenda d p q len).length
  region:Agenda.Area b (cursor+(Agenda.agenda d p q len).length) p q len
  row:index σ 13=q
  last:index σ 17=q+len
  parent:index σ 14=g
  count:index σ 15=n
  dest:index σ 8=Agenda.seed d p q
  pStart:17<p
  qStart:17<q

theorem eitherD (d p q:Nat) : Agenda.seed d p q=p ∨ Agenda.seed d p q=q := by
  induction d generalizing p q with
  | zero=>exact .inr rfl
  | succ d ih=>exact (ih q p).symm

theorem ShapeD.receive (h:ShapeD σ cursor p q base g n d xs.length)
    (e:Done σ τ front xs.length name xs) (pcOK:Small b (front+9)) :
    Walk.ReadyDeck (go τ (front+9)) (front+9) cursor p q base g n d name xs ∧
    index τ 16=index σ 16 := by
  have a:=h.prepare.lo
  have upper:=h.prepare.hi
  have hi:=h.region.hi
  have large:Small b 17:=hi.down (by have:=h.qStart;omega)
  have hold (i:Nat) (sm:Small b i) (ok:i<6 ∨ 10<i) (low:i<p) (high:i<q) :
      index τ i=index σ i:=by
    have dst:=h.dest
    have choose:=eitherD d p q
    exact e.keep _ sm (by omega) (by omega) (by omega) (by omega)
  have reg (i:Nat) (t:i≤17) (ok:i<6 ∨ 10<i) : index τ i=index σ i :=
    hold i (large.down t) ok (by have:=h.pStart;omega) (by have:=h.qStart;omega)
  refine ⟨⟨⟨⟨a,upper,(reg 11 (by decide) (.inr (by decide))).trans h.prepare.head,?_⟩,
      idx_eq pcOK,(reg 12 (by decide) (.inr (by decide))).trans h.limit⟩,
    h.region,?_,h.pStart,h.qStart,
    (reg 13 (by decide) (.inr (by decide))).trans h.row,
    (reg 17 (by decide) (.inr (by decide))).trans h.last,
    (reg 14 (by decide) (.inr (by decide))).trans h.parent,
    (reg 15 (by decide) (.inr (by decide))).trans h.count⟩,
      reg 16 (by decide) (.inr (by decide))⟩
  · intro i j hit
    have l:i<(Agenda.agenda d p q xs.length).length:=(List.getElem?_eq_some_iff.mp hit).choose
    have left:=h.region.left
    have right:=h.region.right
    exact (hold _ (upper.down (by omega)) (by omega) (by omega) (by omega)).trans (h.prepare.cells _ _ hit)
  · change Loaded τ (Agenda.seed d p q) name xs
    rw [←h.dest]
    exact e.output

def paddedD (pc stop miss:Nat) :=
  loop pc (pc+9) ++ (fill (pc+9) (pc+13) ++ Notify.moduleAtD (pc+13) stop miss)

theorem reusableD (L:Lines b pc (paddedD pc stop miss) prog) (atPc:σ.pc.val=pc)
    (finish:Small b stop) (absent:Small b miss)
    (resident:Resident sc u z x buf k j H name mapping c g top r w)
    (shape:ShapeD σ cursor p q base g (grand u) d (2^d))
    (low:22<index σ 8) (seed:index σ 21=index σ 8) (last:index σ 22=index σ 8+2^d)
    (entry:index σ 16=name (Notify.entry x k))
    (axesDeck:Deck σ 6 name (axes x) (axes x).length)
    (hi:Small b (index σ 8+(axes x).length))
    (bank:LowBank sc (grand u) z.book buf) (pin:WordOrbit.Raw.Stable z.book x)
    (orig:Ready sc u z) (pre:Ready sc u x.pre)
    (axis:x.pre.line.desk.shelf.axes=x.line.desk.shelf.axes)
    (sites:Sites pre.state k) (valid:¬Sealed x.line x.book k) (child:Child x.book j k)
    (size:(chosen x j).length≤2^d) :
    ∃τ Y cost,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) cost ∧
      Notify.Answer τ stop miss (if grand u+j∈(qtile u x k).units
        then some (name ((qtile u x k).port (grand u+j))) else none) ∧
      Agenda.Frame σ τ p q (2^d) ∧
      cost≤31*(axes x).length+1+(4*(2^d)+1)+Notify.priceD (grand u) r w d (2^d) := by
  unfold paddedD at L
  have lim:Small b (pc+71):=L.cap
  obtain ⟨select,tail⟩:=Notify.segments L
  obtain ⟨finishFill,call⟩:=Notify.segments tail
  have startOK:Small b (pc+9):=lim.down (by omega)
  have lo:10<index σ 8:=by omega
  obtain ⟨s,T,first,read,filtered,clean,cost⟩:=
    prepare (C:=C) (I:=I) select atPc startOK resident.page resident.regs axesDeck (fun _ h=>h) lo hi
  have prior:Done σ s (pc+9) (chosen x j).length name (chosen x j):=filtered
  obtain ⟨v,ys,_,ev,exactLen,sameSet,fin,price⟩:=
    promote (H:=T) (C:=C) (I:=I) finishFill (lim.down (show pc+13≤pc+71 by omega))
      prior (page_live pre child.key resident.page) low seed last size
  have shape':ShapeD σ cursor p q base g (grand u) d ys.length:=by rw [exactLen];exact shape
  obtain ⟨deck,ret⟩:=shape'.receive fin (lim.down (by omega))
  have after:=resident.survives clean
  have src:=Anchor.anchored orig bank pin pre sites valid child (0:ParityPrice.Lex P)
  obtain ⟨m,V,e⟩:=after.equipped
  have door:Notify.WideD sc u x k j v T name (bid z buf (grand u) x j) mapping
      c g top m r w (pc+13) cursor p q base d V ys:=
    ⟨fin.endPC,shape.region.hi.down (by have:=shape.qStart;omega),ret.trans entry,deck,
      e,after.masks,after.panel⟩
  obtain ⟨τ,Y,t,run,hit,frame,pay⟩:=
    Notify.broadcastD (C:=C) (I:=I) (pc:=pc+13) call finish absent pre axis sites child src sameSet exactLen door
  rw [exactLen] at frame pay
  refine ⟨τ,Y,_,(read.append ev).append run,hit,⟨?_,frame.data.trans fin.matrix,frame.out.trans fin.result⟩,
    Nat.add_le_add (Nat.add_le_add cost price) pay⟩
  intro i si scratch left right
  rw [frame.keep _ si scratch left right]
  have :=eitherD d p q
  have :=shape.dest
  rw [exactLen] at fin
  exact fin.keep _ si (by omega) (by omega) (by omega) (by omega)


theorem padded_issueD {bill:Bill} {t:WordAudit.Tick F P}
    (track:Tracked u x D) (paid:Debit a D y E bill) (issue:Issued u x bill D E t)
    (mj:j∈t.children) (room:6*grand u≤2^d) (L:Lines b pc (paddedD pc stop miss) prog) (atPc:σ.pc.val=pc)
    (finish:Small b stop) (absent:Small b miss)
    (axesDeck:Deck σ 6 name (axes x) (axes x).length)
    (hi:Small b (index σ 8+(axes x).length))
    (bank:LowBank sc (grand u) z.book buf) (pin:WordOrbit.Raw.Stable z.book x)
    (orig:Ready sc u z)
    (low:22<index σ 8) (seed:index σ 21=index σ 8) (last:index σ 22=index σ 8+2^d)
    (shape:ShapeD σ cursor p q base g (grand u) d (2^d)) :
    ∃k δ,t.key=some (k,δ) ∧
      (Resident sc u z x buf k j H name mapping c g top r w →
      index σ 16=name (Notify.entry x k) →
      ∃τ Y cost,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) cost ∧
        Notify.Answer τ stop miss (if grand u+j∈t.units
          then some (name ((qtile u x k).port (grand u+j))) else none) ∧
        Agenda.Frame σ τ p q (2^d) ∧
        cost≤186*grand u+1+(4*(2^d)+1)+Notify.priceD (grand u) r w d (2^d)) := by
  obtain ⟨_,live⟩:=track
  have lim:(axes x).length≤6*grand u:=(a.state.bounded live).2
  have cols:(chosen x j).length≤6*grand u:=Nat.le_trans (List.length_filter_le _ _) lim
  rcases issue.origin with ⟨rfl,_⟩|⟨k,δ,rfl,_,won,_,mask⟩
  · exact False.elim (List.not_mem_nil mj)
  obtain ⟨rev,checked⟩:=List.mem_filter.mp mj
  have child:=(mask j (List.mem_reverse.mp rev)).mp checked
  cases paid.event with
  | release closed trail clean same names evt cap old fee =>
    have sites:=Doorway.sites old evt same
    have eq:=Option.some.inj (old.selected.symm.trans won)
    subst k
    rename_i _ _ _ _ _ k _
    have valid:¬Sealed x.line x.book k:=by
      intro sealedOk
      have fresh:Sealed x.pre.line x.book k:=by
        unfold Sealed
        rw [trail.structural.1,trail.structural.2.1]
        exact sealedOk
      exact fresh.notFalling sites.pay
    refine ⟨k,δ,rfl,?_⟩
    intro resident entry
    obtain ⟨τ,Y,cost,run,hit,frame,pay⟩:=
      reusableD (C:=C) (I:=I) L atPc finish absent resident shape low seed last entry axesDeck hi bank pin
        orig (a.before closed) trail.structural.2.2.2.1 sites valid child (Nat.le_trans cols room)
    exact ⟨τ,Y,cost,run,hit,frame,by omega⟩
  | _=>contradiction


#print axioms padded_issueD
end Foreign.Exact.Select
end WordAudit
-- WordAuditBindGuard.lean
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open ParityPriceRead (Enc)
open WordRAM
open WordGram (Terms combination)
variable {m k j i r w b v:Nat} {mem:Mem b} {ρ:Env b}

namespace Foreign.Exact.Weave
open WordAudit.Foreign.Exact.Select
open WordAudit.Foreign.Exact.Merge
open WordRAM.Native WordRAM.Ordinary
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:ParityPrice.Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}


open WordOrbit.Address (axes)

open WordAudit.Anchor (Pinned matrix bid)
open WordOrbit.Raw (LowBank)
open PortChart.Exit.Doorway (Sites)
open FiveIndexCost (depth)
variable {buf:Nat→Nat→Int} {Y:File b} {cursor p miss front:Nat}


namespace Watch
def saved (reg:Reg) : Bool :=
  match reg with
  | .outer | .inner | .blk | .seen | .labels | .blocks => false
  | _ => true

def scratch:Cmd→Bool
  | .store .label _ .zero _ _ | .store .coeff _ .zero _ _ => true
  | .both x y => scratch x && scratch y
  | .loop .. | .store .. => false

def valid : Code → Bool
  | .ordinary .. | .branch .. => true
  | .capture d _ | .lit d _ | .compute _ d _ | .loadWeight d _ => !saved d
  | .execute true op => scratch op
  | _ => false

def clean (op:Code) : Code := if valid op then op else .ordinary .abort

theorem exact_cycle : (paddedD pc stop miss).map clean = paddedD pc stop miss := by rfl

def kept (H Y : File b) : Prop := Y.main = H.main ∧
   Keep H.aux Y.aux ∧
   (∀d,saved d → Y.env d=H.env d)

theorem kept.refl (H:File b) : kept H H := ⟨rfl,fun _ _ _ _ _=>rfl,fun _ _=>rfl⟩
theorem kept.trans {A B D:File b} (ab:kept A B) (bd:kept B D) : kept A D := by
  refine ⟨bd.1.trans ab.1,?_,fun d ok=>(bd.2.2 _ ok).trans (ab.2.2 _ ok)⟩
  exact fun a i j k ok=>(bd.2.1 a i j k ok).trans (ab.2.1 a i j k ok)

theorem reg_write {d:Reg} {e:Int} (v:(!saved d)=true) :
    kept H {H with env:=bind H.env d e} := by
  refine ⟨rfl,fun _ _ _ _ _=>rfl,?_⟩
  intro i s
  have ne:i≠d:=by rintro rfl; simp [s] at v
  simp [WordRAM.bind,ne]

theorem zero_val {j n:Nat} (e:Eval mem ρ .zero j n) : j=0 := by
  generalize hx : (j:Int) = z at e
  cases e
  omega

theorem store_write {n:Nat} {h:Mem b} {a:Bank} {e f l:Expr}
    (aok:a=.label ∨ a=.coeff) (run:Exec h ρ (.store a e .zero f l) mem n) :
    Keep h mem := by
  cases run with
  | store _ y _ _ =>
    obtain rfl:=zero_val y
    intro bank i j k test
    unfold WordRAM.get put
    split
    case isFalse=>rfl
    rename_i eq
    exfalso
    rcases test with v|v|⟨_,small,nz⟩
    · rcases aok with rfl|rfl <;>cases v <;>cases eq.1
    · rcases aok with rfl|rfl <;>cases v <;>cases eq.1
    exact nz ((idx_eq small).symm.trans eq.2.2.1)

theorem valid_cut {h:Mem b} {cost:Nat} (c:Cmd) (ok:scratch c=true)
    (run:Exec h ρ c mem cost) : Keep h mem:=by
  induction c generalizing h mem cost with
  | loop => contradiction
  | both a b ih jh =>
    cases run with
    | both X Y =>
      obtain ⟨f,s⟩:=Bool.and_eq_true _ _ |>.mp ok
      exact fun _ _ _ _ v=>(jh s Y _ _ _ _ v).trans (ih f X _ _ _ _ v)
  | store a x y t z =>
    cases y <;>cases a <;>try contradiction
    all_goals first | exact store_write (.inl rfl) run | exact store_write (.inr rfl) run

variable {s t:Machine b f} {cost:Nat}
theorem store_ok {lane:Bool} {c:Cmd} (ok:valid (.execute lane c)=true)
    (run:Exec (H.bank lane) H.env c mem cost) : kept H (H.save lane mem) := by
  cases lane with
  | false=>contradiction
  | true=>exact ⟨rfl,valid_cut c ok run,fun _ _=>rfl⟩

theorem step {o:Out b f} {op:Code}
    (ok:valid op=true) (d:Do C I σ H op o cost) (e:o=.step t) : kept H t.file := by
  cases d with
  | core op =>
    unfold lift at e
    split at e <;> cases e
    exact kept.refl H
  | capture => cases e;exact reg_write ok
  | lit => cases e;exact reg_write ok
  | weight => cases e;exact reg_write ok
  | compute => cases e;exact reg_write ok
  | execute run => cases e;exact store_ok ok run
  | prepare => contradiction
  | branch => cases e;exact kept.refl _

theorem getD (prog:List Code) (n:Nat) :
    (prog.map clean).getD n (.ordinary .abort) =
    clean (prog.getD n (.ordinary .abort)) := by
  simp only [List.getD,List.getElem?_map]
  cases prog[n]? <;> rfl

theorem slice {chunk:List Code} (L:Lines b pc chunk prog) (h:chunk.map clean=chunk) :
    Lines b pc chunk (prog.map clean) := by
  refine ⟨L.cap,?_⟩
  intro i hi
  rw [getD,L.line _ hi,←getD,h]

theorem tick (d:WordRAM.Native.Tick C I (prog.map clean) s (.step t) cost) :
    WordRAM.Native.Tick C I prog s (.step t) cost ∧ kept s.file t.file := by
  unfold WordRAM.Native.Tick WordRAM.Native.fetch at *
  rw [getD] at d
  unfold clean at d
  split at d
  · exact ⟨d,step (by assumption) d rfl⟩
  cases d

theorem run {o:Out b f} (d:Run C I (prog.map clean) s o cost) (e:o=.step t) :
    Run C I prog s o cost ∧ kept s.file t.file := by
  induction d with
  | one op =>
    cases e
    exact ⟨.one (tick op).1,(tick op).2⟩
  | more op tail ih =>
    obtain ⟨next,later⟩:=ih e
    exact ⟨.more (tick op).1 next,(tick op).2.trans later⟩

#print axioms run
end Watch

theorem kept_issue {bill:Bill} {t:WordAudit.Tick F P}
    (track:Tracked u x D) (paid:Debit a D y E bill) (issue:Issued u x bill D E t)
    (mj:j∈t.children) (room:6*grand u≤2^d) (L:Lines b pc (paddedD pc stop miss) prog) (atPc:σ.pc.val=pc)
    (finish:Small b stop) (absent:Small b miss)
    (axesDeck:Deck σ 6 name (axes x) (axes x).length)
    (hi:Small b (index σ 8+(axes x).length))
    (bank:LowBank sc (grand u) z.book buf) (pin:WordOrbit.Raw.Stable z.book x)
    (orig:Ready sc u z)
    (low:22<index σ 8) (seed:index σ 21=index σ 8) (last:index σ 22=index σ 8+2^d)
    (shape:ShapeD σ cursor p q base g (grand u) d (2^d)) :
    ∃k δ,t.key=some (k,δ) ∧
      (Resident sc u z x buf k j H name mapping c g top r w →
      index σ 16=name (Notify.entry x k) →
      ∃τ Y cost,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) cost ∧
        Notify.Answer τ stop miss (if grand u+j∈t.units
          then some (name ((qtile u x k).port (grand u+j))) else none) ∧
        Agenda.Frame σ τ p q (2^d) ∧
        Watch.kept H Y ∧ cost≤186*grand u+1+(4*(2^d)+1)+Notify.priceD (grand u) r w d (2^d)) := by
  obtain ⟨k,δ,found,go⟩:=padded_issueD (C:=C) (I:=I) (H:=H) (mapping:=mapping)
    (c:=c) (r:=r) (w:=w) track paid issue mj room (Watch.slice L Watch.exact_cycle) atPc
    finish absent axesDeck hi bank pin orig low seed last shape
  refine ⟨k,δ,found,?_⟩
  intro resident entry
  obtain ⟨τ,Y,cost,run,ans,safe,pay⟩:=go resident entry
  obtain ⟨path,file⟩:=Watch.run run rfl
  exact ⟨τ,Y,cost,path,ans,safe,file,pay⟩

#print axioms kept_issue
end Foreign.Exact.Weave
end WordAudit
