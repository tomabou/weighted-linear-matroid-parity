import WordAuditResident
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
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

namespace Foreign.Bisect
open WordAudit.Foreign.Merge
open WordRAM.Native WordRAM.Ordinary
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}


open PortChart.Exit.Doorway (Sites)
open PortEpoch.Physical.Sparse (bitReal)

variable {miss e:Nat}

open FiveIndexCost (depth)
variable {cursor worker hook posA p:Nat}

theorem selected_many (L:Lines b pc (code pc stop) prog) (atPc:σ.pc.val=pc) (fin:Small b stop)
    (pre:Ready sc u x.pre) (axis:x.pre.line.desk.shelf.axes=x.line.desk.shelf.axes)
    (sites:Sites pre.state k) (child:Child x.book j k)
    (sel:grand u+j∈(qtile u x k).units)
    (off:x.book.sets j (x.pre.line.desk.s.entry (x.book.stalk k))=false)
    (eq:Desk sc u x k j H name tag mapping c g top m r w V)
    (src:Bids (grand u) sc x δ j tag) (d:Nat)
    (sameSet:∀i,i∈xs ↔ i∈chosen x j) (size:xs.length≤2^d)
    (tape:Data σ base (tree d q xs.length base)) (ptr:index σ 7=base)
    (zero:index σ 2=0) (lo:7<q) (hi:Small b (q+xs.length))
    (cells:Loaded σ q name (sort (compareBy (key (grand u) tag)) d xs).1) :
    ∃τ Y cost,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) cost ∧ τ.pc.val=stop ∧
      index τ 6=name ((qtile u x k).port (grand u+j)) ∧
      Desk sc u x k j Y name tag mapping c g top m r w V ∧
      Frame σ τ ∧ cost≤5+d*(18+96*grand u) := by
  obtain ⟨mem,same⟩:=digested pre axis sites child sel off src
  obtain ⟨perm,order,_⟩:=orderBy (key (grand u) tag) d xs size
  exact found L atPc fin pre child.key eq src d (by rw [perm.length_eq];exact tape) ptr zero lo
    (by rw [perm.length_eq];exact hi) cells (by rw [perm.length_eq];exact size) (fun ⦃i⦄ mi=>(sameSet i).mp (perm.subset mi)) order
    (perm.mem_iff.mpr ((sameSet _).mpr mem)) same (fun _ a h=>distinguish pre sites child src a mem h)

theorem release_many (L:Host b start worker hook pc stop prog)
    (pre:Ready sc u x.pre) (axis:x.pre.line.desk.shelf.axes=x.line.desk.shelf.axes)
    (sites:Sites pre.state k) (child:Child x.book j k)
    (sel:grand u+j∈(qtile u x k).units)
    (off:x.book.sets j (x.pre.line.desk.s.entry (x.book.stalk k))=false)
    (src:Bids (grand u) sc x δ j tag) (sameSet:∀i,i∈xs ↔ i∈chosen x j) (size:xs.length≤2^d)
    (deck:ReadyDeck σ start cursor p q base g (grand u) d name xs)
    (eq:Equipped x j H name tag mapping c top m r w (grand u) V H.aux)
    (layout:Layout sc u x k j H.aux mapping r w c g) :
    ∃τ Y cost,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) cost ∧ τ.pc.val=stop ∧
      index τ 6=name ((qtile u x k).port (grand u+j)) ∧
      Desk sc u x k j Y name tag mapping c g top m r w V ∧
      Agenda.Frame σ τ p q xs.length ∧
      cost≤fee (grand u) r w d xs.length := by
  obtain ⟨s,X,cost,run,atHook,loaded,state,post,pay⟩:=
    Agenda.ordered (C:=C) (I:=I) L.sorting src d deck.prepare deck.region eq deck.fresh size
      (fun i e=>(sameSet i).mp e)
  obtain ⟨data,z,row,parent,n⟩:=deck.after post
  have large:Small b 15:=data.hi.down (by have:=deck.root;omega)
  obtain ⟨t,A,mid,atB,h7,ready,clean⟩:=
    link_run (C:=C) (I:=I) L.bridge atHook (L.find.cap.down (by omega)) state layout large row parent n
  have zero:index t 2=0:=(clean.keep _ (large.down (by decide)) (by decide) (by decide)).trans z
  have lo:7<q:=by have:=deck.root;have:=deck.disjoint.2;omega
  have high:=deck.region.hi
  have len:=(orderBy (key (grand u) tag) d xs size).1.length_eq
  obtain ⟨τ,Y,bill,last,atStop,h6,close,final,paid⟩:=
    selected_many (C:=C) (I:=I) L.find atB L.endok pre axis sites child sel off ready src d sameSet size
      (data.survives clean) h7 zero lo high (kept lo (by rw [len];exact high) loaded clean)
  exact ⟨τ,Y,_,(run.append mid).append last,atStop,h6,close,compose post (clean.trans final),
    by unfold fee;omega⟩


end Foreign.Bisect
namespace Foreign.Notify
open WordAudit.Foreign.Merge
open WordRAM.Native WordRAM.Ordinary
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}


open PortChart.Exit.Doorway (Sites)
open PortEpoch.Physical.Sparse (bitReal)

variable {miss e:Nat}

open FiveIndexCost (depth)
variable {cursor worker hook posA p:Nat}

structure Wide (sc:Scalars P) (u:Input F P) (x:Sheet F P) (k j:Nat) (σ:State b f)
    (H:File b) (name:Nat→Nat) (tag:Nat→Nat→Int) (mapping:Coord→Option Nat)
    (c g top m r w pc cursor p q base d:Nat) (V:Store) (xs:List Nat) : Prop where
  init:σ.pc.val=pc
  large:Small b 16
  entryAt:index σ 16=name (entry x k)
  deck:Bisect.ReadyDeck (go σ (pc+9)) (pc+9) cursor p q base g (grand u) d name xs
  eq:Equipped x j H name tag mapping c top m r w (grand u) V H.aux
  masks:Layout sc u x k j H.aux mapping r w c g
  active:Panel sc u x k j H.aux c g (name (entry x k))

theorem broadcast (L:Lines b pc (moduleAt pc stop miss) prog) (finish:Small b stop) (absent:Small b miss)
    (pre:Ready sc u x.pre) (axis:x.pre.line.desk.shelf.axes=x.line.desk.shelf.axes)
    (sites:Sites pre.state k) (child:Child x.book j k)
    (src:Bids (grand u) sc x δ j tag) (sameSet:∀i,i∈xs ↔ i∈chosen x j) (size:xs.length≤2^d)
    (state:Wide sc u x k j σ H name tag mapping c g top m r w pc cursor p q base d V xs) :
    ∃τ Y cost,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) cost ∧
      Answer τ stop miss (if grand u+j∈(qtile u x k).units
        then some (name ((qtile u x k).port (grand u+j))) else none) ∧
      Agenda.Frame σ τ p q xs.length ∧
      cost≤price (grand u) r w d xs.length := by
  obtain ⟨initial,rest⟩:=assembly L finish
  have parent:index σ 14=g:=state.deck.parent
  have count:index σ 15=grand u:=state.deck.count
  obtain ⟨cost,run,e,fee⟩:=route_run (C:=C) (I:=I) initial state.init state.large
    parent count state.entryAt state.eq pre sites state.active
  have act:=activate pre sites child
  unfold splitAt at run
  unfold price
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
      Bisect.release_many (C:=C) (I:=I) rest pre axis sites child hit (Bool.eq_false_iff.mpr gate) src
        sameSet size state.deck e state.masks
    exact ⟨τ,Y,_,run.append go',⟨pc',out⟩,⟨frame.keep,frame.data,frame.out⟩,by omega⟩
  rw [ite_eq_right hit]
  rw [ite_eq_right (fun h=>hit (act.mp h))] at run
  exact ⟨_,_,_,run,idx_eq absent,⟨fun _ _ _ _ _=>rfl,rfl,rfl⟩,by omega⟩



#print axioms broadcast
end Foreign.Notify
end WordAudit
