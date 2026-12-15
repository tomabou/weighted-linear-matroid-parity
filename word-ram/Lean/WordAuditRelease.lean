import WordAuditFind
import WordAuditSortRun
import WordCPUFork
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


variable {saved:Mem b} {hook p:Nat}

theorem preserve (e:Keep saved H.aux) (large:Small b 3)
    (layout:Layout sc u x k j saved mapping r w c g) :
    Layout sc u x k j H.aux mapping r w c g := by
  have t:Small b 2:=large.down (by decide)
  have s:Small b 1:=large.down (by decide)
  constructor
  · intro i mi
    rw [e .coeff i 1 _ (.inr (.inr ⟨.inr rfl,s,by decide⟩))]
    exact layout.orientation i mi
  · intro i mi
    rw [e .coeff i 2 _ (.inr (.inr ⟨.inr rfl,t,by decide⟩))]
    exact layout.owner i mi
  · intro i mi
    rw [e .coeff i 3 _ (.inr (.inr ⟨.inr rfl,large,by decide⟩))]
    exact layout.active i mi

/-- Register 13 points to the root record, 14 names the active parent, and
15 holds the number of digits. They are unchanged by the preceding sort. -/
def link (pc:Nat) : List Code := [
  .ordinary (.mov (.reg 7) (.reg 13)),
  .capture .inner (.reg 14),
  .capture .labels (.reg 15),
  .lit .blocks 3,
  .ordinary (.jump pc)]

theorem link_run (L:Lines b hook (link pc) prog) (atPc:σ.pc.val=hook) (fin:Small b pc)
    (e:Equipped x j H name tag mapping c top m r w (grand u) V saved)
    (layout:Layout sc u x k j saved mapping r w c g)
    (large:Small b 15) (root:index σ 13=base) (parent:index σ 14=g)
    (count:index σ 15=grand u) :
    ∃τ Y,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) 9 ∧ τ.pc.val=pc ∧ index τ 7=base ∧
      Desk sc u x k j Y name tag mapping c g top m r w V ∧ Frame σ τ := by
  have hi:Small b (hook+5):=L.cap
  have sm:Small b 7:=large.down (by decide)
  have sg:Small b g:=by rw [←parent];exact inside σ 14
  have sn:Small b (grand u):=by rw [←count];exact inside σ 15
  have fit:Fits b (3:Int):=nat_fits (large.down (by decide : 3≤15))
  let s:=set σ 7 (index σ 13)
  let A:File b:={H with env:=WordRAM.bind H.env .inner g}
  let B:File b:={A with env:=WordRAM.bind A.env .labels (grand u)}
  let D:File b:={B with env:=WordRAM.bind B.env .blocks 3}
  let t:=next (next (next s))
  have p1:s.pc.val=hook+1:=setpc atPc (hi.down (by omega))
  have p2:(next s).pc.val=hook+2:=nextpc p1 (hi.down (by omega))
  have p3:(next (next s)).pc.val=hook+3:=nextpc p2 (hi.down (by omega))
  have p4:t.pc.val=hook+4:=nextpc p3 (hi.down (by omega))
  have clean:Frame σ s:=Frame.move σ sm (.inr rfl) _
  have e0:WordRAM.Native.Tick C I prog ⟨σ,H⟩ (.step ⟨s,H⟩) 1:=
    L.issue (i:=0) (op:=.mov (.reg 7) (.reg 13)) (show 0<5 by decide) atPc rfl rfl
  have e1:WordRAM.Native.Tick C I prog ⟨s,H⟩ (.step ⟨next s,A⟩) 3:=by
    unfold WordRAM.Native.Tick WordRAM.Native.fetch
    rw [p1,L.line _ (show 1<5 by decide)]
    have v:=Do.capture (C:=C) (I:=I) (σ:=s) (H:=H) .inner (.reg 14)
    have h:labelAt s (.reg 14)=g:=(clean.keep _ (large.down (by decide)) (by decide) (by decide)).trans parent
    rw [h] at v
    exact v
  have e2:WordRAM.Native.Tick C I prog ⟨next s,A⟩ (.step ⟨next (next s),B⟩) 3:=by
    unfold WordRAM.Native.Tick WordRAM.Native.fetch
    rw [p2,L.line _ (show 2<5 by decide)]
    have v:=Do.capture (C:=C) (I:=I) (σ:=next s) (H:=A) .labels (.reg 15)
    have h:labelAt (next s) (.reg 15)=grand u:=(clean.keep _ large (by decide) (by decide)).trans count
    rw [h] at v
    exact v
  have e3:WordRAM.Native.Tick C I prog ⟨next (next s),B⟩ (.step ⟨t,D⟩) 1:=by
    unfold WordRAM.Native.Tick WordRAM.Native.fetch
    rw [p3,L.line _ (show 3<5 by decide)]
    exact Do.lit .blocks fit
  have e4:WordRAM.Native.Tick C I prog ⟨t,D⟩ (.step ⟨go t pc,D⟩) 1:=
    L.issue (i:=4) (op:=.jump pc) (show 4<5 by decide) p4 rfl rfl
  have readG:atReg A.env .inner g:=by simp [A,atReg,WordRAM.bind,decode (nat_fits sg)]
  have readN:atReg B.env .labels (grand u):=by simp [B,atReg,WordRAM.bind,decode (nat_fits sn)]
  have read3:atReg D.env .blocks (3:Nat):=by simp [D,atReg,WordRAM.bind,decode fit]
  exact ⟨go t pc,D,.more e0 (.more e1 (.more e2 (.more e3 (.one e4)))),idx_eq fin,
    (set_ok (σ:=σ) (i:=7) (inside σ 13)).trans root,
    ⟨e.store,preserve (H:=H) e.preserved (large.down (by decide)) layout,e.slot,readG,readN,
      e.one,e.args.terms,read3,e.minus,large.down (by decide)⟩,
    ⟨clean.keep,clean.data,clean.out⟩⟩


variable {cursor worker:Nat}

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
  directory:Data σ base (tree d q xs.length base)
  root:15<base
  disjoint:base+(tree d q xs.length base).length≤p ∧ base+(tree d q xs.length base).length≤q
  empty:index σ 2=0
  row:index σ 13=base
  parent:index σ 14=g
  count:index σ 15=n

theorem ReadyDeck.after (h:ReadyDeck σ start cursor p q base g n d name xs)
    (e:Agenda.Frame σ τ p q xs.length) :
    Data τ base (tree d q xs.length base) ∧ index τ 2=0 ∧ index τ 13=base ∧
      index τ 14=g ∧ index τ 15=n := by
  obtain ⟨a,z⟩:=h.disjoint
  have lo:=h.root
  have large:=h.directory.hi
  refine ⟨⟨h.directory.lo,large,?_⟩,?_,?_,?_,?_⟩
  · intro i v hit
    have lt:i<(tree d q xs.length base).length:=(List.getElem?_eq_some_iff.mp hit).choose
    rw [e.keep _ (large.down (by omega)) (by omega) (by omega) (by omega)]
    exact h.directory.cells _ _ hit
  all_goals
    rw [e.keep _ (large.down (by omega)) (by omega) (by omega) (by omega)]
  · exact h.empty
  · exact h.row
  · exact h.parent
  · exact h.count

theorem compose (e:Agenda.Frame σ τ p q n) {s:State b f} (m:Frame τ s) :
    Agenda.Frame σ s p q n :=
  ⟨fun _ h z a b=>(m.keep _ h (by omega) (by omega)).trans (e.keep _ h z a b),
    m.data.trans e.data,m.out.trans e.out⟩

open PortChart.Exit.Doorway (Sites)

def fee (G r w d n:Nat) :=
  Agenda.sortCharge r w d n + 14 + d*(18+96*G)

theorem release (L:Host b start worker hook pc stop prog)
    (pre:Ready sc u x.pre) (axis:x.pre.line.desk.shelf.axes=x.line.desk.shelf.axes)
    (sites:Sites pre.state k) (child:Child x.book j k)
    (sel:grand u+j∈(qtile u x k).units)
    (off:x.book.sets j (x.pre.line.desk.s.entry (x.book.stalk k))=false)
    (src:Bids (grand u) sc x δ j tag) (size:(chosen x j).length≤2^d)
    (deck:ReadyDeck σ start cursor p q base g (grand u) d name (chosen x j))
    (eq:Equipped x j H name tag mapping c top m r w (grand u) V H.aux)
    (layout:Layout sc u x k j H.aux mapping r w c g) :
    ∃τ Y cost,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) cost ∧ τ.pc.val=stop ∧
      index τ 6=name ((qtile u x k).port (grand u+j)) ∧
      Desk sc u x k j Y name tag mapping c g top m r w V ∧
      Agenda.Frame σ τ p q (chosen x j).length ∧
      cost≤fee (grand u) r w d (chosen x j).length := by
  obtain ⟨s,X,cost,run,atHook,loaded,state,post,pay⟩:=
    Agenda.ordered (C:=C) (I:=I) L.sorting src d deck.prepare deck.region eq deck.fresh size
      (fun _ e=>e)
  obtain ⟨data,z,row,parent,n⟩:=deck.after post
  have large:Small b 15:=data.hi.down (by have:=deck.root;omega)
  obtain ⟨t,A,mid,atB,h7,ready,clean⟩:=
    link_run (C:=C) (I:=I) L.bridge atHook (L.find.cap.down (by omega)) state layout large row parent n
  have zero:index t 2=0:=(clean.keep _ (large.down (by decide)) (by decide) (by decide)).trans z
  have lo:7<q:=by have:=deck.root;have:=deck.disjoint.2;omega
  have high:=deck.region.hi
  have len:=(orderBy (key (grand u) tag) d (chosen x j) size).1.length_eq
  obtain ⟨τ,Y,bill,last,atStop,h6,close,final,paid⟩:=
    selected_port (C:=C) (I:=I) L.find atB L.endok pre axis sites child sel off ready src d size
      (data.survives clean) h7 zero lo high (kept lo (by rw [len];exact high) loaded clean)
  exact ⟨τ,Y,_,(run.append mid).append last,atStop,h6,close,compose post (clean.trans final),
    by unfold fee;omega⟩

#print axioms release

#print axioms link_run
end Foreign.Bisect
end WordAudit
