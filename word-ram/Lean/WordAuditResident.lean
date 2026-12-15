import WordAuditFilter
import WordAuditModule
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

namespace Foreign.Select
open WordAudit.Foreign.Merge
open WordRAM.Native WordRAM.Ordinary
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:Lex P}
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

structure Resident (sc:Scalars P) (u:Input F P) (z x:Sheet F P)
    (buf:Nat→Nat→Int) (k j:Nat) (H:File b) (name:Nat→Nat) (mapping:Coord→Option Nat)
    (c g top r w:Nat) : Prop where
  page:Page x name top j c H.aux
  regs:Regs H.env c
  dims:Call H.env 2 r w
  safe:Room b 2 1 2 w
  room:Small b (axes z).length
  child:Small b c
  orderOK:∀d<grand u,mapping (d,0)=some d
  priced:Radix.Ready H.aux (axes z).length (grand u)
    (flat (matrix z buf (grand u) mapping)) (grand u)
  masks:Layout sc u x k j H.aux mapping r w c g
  panel:Notify.Panel sc u x k j H.aux c g (name (Notify.entry x k))

theorem Resident.survives (h:Resident sc u z x buf k j H name mapping c g top r w)
    (e:StableFile H Y) : Resident sc u z x buf k j Y name mapping c g top r w := by
  have stay (reg:Reg) (v:Int) (ne:reg≠.outer) (old:atReg H.env reg v) :
      atReg Y.env reg v:=by unfold atReg;rw [e.survives _ ne];exact old
  exact ⟨e.aux.symm ▸ h.page,⟨stay _ _ (by decide) h.regs.child,stay _ _ (by decide) h.regs.one,
    stay _ _ (by decide) h.regs.two,stay _ _ (by decide) h.regs.five,stay _ _ (by decide) h.regs.minus⟩,
    ⟨stay _ _ (by decide) h.dims.terms,stay _ _ (by decide) h.dims.blocks,
     stay _ _ (by decide) h.dims.width⟩,h.safe,h.room,h.child,h.orderOK,e.aux.symm ▸ h.priced,
    e.aux.symm ▸ h.masks,e.aux.symm ▸ h.panel⟩

theorem Resident.equipped (h:Resident sc u z x buf k j H name mapping c g top r w)
    (p:Pinned z x name top) (orig:Ready sc u z) (pre:Ready sc u x.pre)
    (sites:Sites pre.state k) (valid:¬Sealed x.line x.book k) (child:Child x.book j k) :
    Equipped x j H name (bid z buf (grand u) x j) mapping c top (axes z).length r w
      (grand u) (matrix z buf (grand u) mapping) H.aux := by
  obtain ⟨tip,lookup⟩:=Anchor.lookup (buf:=buf) (n:=grand u) (mapping:=mapping)
    p orig pre sites valid child
  refine ⟨Keep.refl _,?_,h.regs.child,h.regs.one,h.regs.minus,h.dims,h.safe⟩
  refine ⟨p.ok,h.page.small,h.room,h.child,h.orderOK,h.priced,Anchor.matrix_bounded _ _ _ _,
    ⟨_,tip,h.page.tip⟩,?_⟩
  intro i mi
  refine ⟨(lookup i mi).1,?_⟩
  intro a e d hd
  have ident:name (x.book.tip j)=a:=Int.ofNat_inj.mp (h.page.tip.symm.trans e)
  rw [←ident]
  have hit:=(lookup i mi).2 (d,0)
  simpa [h.orderOK d hd,flat] using hit

/-- Data-only shape of the reader and binary link tables. No index
in the decks is presumed to contain a chosen candidate yet. -/
structure Shape (σ:State b f) (cursor p q base g n d len:Nat) : Prop where
  prepare:Agenda.Raw σ cursor (Agenda.agenda d p q len)
  limit:index σ 12=cursor+(Agenda.agenda d p q len).length
  region:Agenda.Area b (cursor+(Agenda.agenda d p q len).length) p q len
  directory:Bisect.Data σ base (Bisect.tree d q len base)
  root:16<base
  disjoint:base+(Bisect.tree d q len base).length≤p ∧ base+(Bisect.tree d q len base).length≤q
  empty:index σ 2=0
  row:index σ 13=base
  parent:index σ 14=g
  count:index σ 15=n
  dest:index σ 8=Agenda.seed d p q
  pStart:16<p
  qStart:16<q

theorem either (d p q:Nat) : Agenda.seed d p q=p ∨ Agenda.seed d p q=q := by
  induction d generalizing p q with
  | zero=>exact .inr rfl
  | succ d ih=>exact (ih q p).symm

theorem Shape.receive (h:Shape σ cursor p q base g n d xs.length)
    (e:Done σ τ front xs.length name xs) (pcOK:Small b (front+9)) :
    Bisect.ReadyDeck (go τ (front+9)) (front+9) cursor p q base g n d name xs ∧
    index τ 16=index σ 16 := by
  have a:=h.prepare.lo
  have upper:=h.prepare.hi
  have dir:=h.directory
  have hi:=dir.hi
  have root:=h.root
  have large:Small b 16:=hi.down (by omega)
  have hold (i:Nat) (sm:Small b i) (ok:i<6 ∨ 10<i) (low:i<p) (high:i<q) :
      index τ i=index σ i:=by
    have dst:=h.dest
    have choose:=either d p q
    exact e.keep _ sm (by omega) (by omega) (by omega) (by omega)
  have reg (i:Nat) (t:i≤16) (ok:i<6 ∨ 10<i) : index τ i=index σ i :=
    hold i (large.down t) ok (by have:=h.pStart;omega) (by have:=h.qStart;omega)
  refine ⟨⟨⟨⟨a,upper,(reg 11 (by decide) (.inr (by decide))).trans h.prepare.head,?_⟩,
      idx_eq pcOK,(reg 12 (by decide) (.inr (by decide))).trans h.limit⟩,
    h.region,?_,⟨dir.lo,dir.hi,?_⟩,by omega,h.disjoint,
    (reg 2 (by decide) (.inl (by decide))).trans h.empty,
    (reg 13 (by decide) (.inr (by decide))).trans h.row,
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
  · intro i j hit
    have l:i<(Bisect.tree d q xs.length base).length:=(List.getElem?_eq_some_iff.mp hit).choose
    obtain ⟨left,right⟩:=h.disjoint
    exact (hold _ (hi.down (by omega)) (by omega) (by omega) (by omega)).trans (dir.cells _ _ hit)
 

def block (pc stop miss:Nat) :=
  loop pc (pc+9) ++ Notify.moduleAt (pc+9) stop miss

theorem process (L:Lines b pc (block pc stop miss) prog) (atPc:σ.pc.val=pc)
    (finish:Small b stop) (absent:Small b miss)
    (resident:Resident sc u z x buf k j H name mapping c g top r w)
    (shape:Shape σ cursor p q base g (grand u) d (chosen x j).length)
    (entry:index σ 16=name (Notify.entry x k))
    (axesDeck:Deck σ 6 name (axes x) (axes x).length)
    (hi:Small b (index σ 8+(axes x).length))
    (bank:LowBank sc (grand u) z.book buf) (pin:Pinned z x name top)
    (orig:Ready sc u z) (pre:Ready sc u x.pre)
    (axis:x.pre.line.desk.shelf.axes=x.line.desk.shelf.axes)
    (sites:Sites pre.state k) (valid:¬Sealed x.line x.book k) (child:Child x.book j k)
    (size:(chosen x j).length≤2^d) :
    ∃τ Y cost,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) cost ∧
      Notify.Answer τ stop miss (if grand u+j∈(qtile u x k).units
        then some (name ((qtile u x k).port (grand u+j))) else none) ∧
      Agenda.Frame σ τ p q (chosen x j).length ∧
      cost≤31*(axes x).length+1+Notify.price (grand u) r w d (chosen x j).length := by
  unfold block at L
  have lim:Small b (pc+60):=L.cap
  obtain ⟨select,call⟩:=Notify.segments L
  have startOK:Small b (pc+9):=lim.down (by omega)
  have lo:10<index σ 8:=by
    have :=either d p q
    have :=shape.dest
    have :=shape.pStart
    have :=shape.qStart
    omega
  obtain ⟨s,T,first,read,filtered,clean,cost⟩:=
    prepare (C:=C) (I:=I) select atPc startOK resident.page resident.regs axesDeck (fun _ h=>h) lo hi
  have fin:Done σ s (pc+9) (chosen x j).length name (chosen x j):=filtered
  obtain ⟨deck,ret⟩:=shape.receive fin (lim.down (by omega))
  have after:=resident.survives clean
  have src:=Anchor.anchored orig bank pin.roots pre sites valid child (0:Lex P)
  have door:Notify.AtDoor sc u x k j s T name (bid z buf (grand u) x j) mapping
      c g top (axes z).length r w (pc+9) cursor p q base d (matrix z buf (grand u) mapping):=
    ⟨fin.endPC,shape.directory.hi.down (by have:=shape.root;omega),ret.trans entry,deck,
      after.equipped pin orig pre sites valid child,after.masks,after.panel⟩
  obtain ⟨τ,Y,t,run,hit,frame,pay⟩:=
    Notify.process (C:=C) (I:=I) (pc:=pc+9) call finish absent pre axis sites child src size door
  refine ⟨τ,Y,_,read.append run,hit,⟨?_,frame.data.trans fin.matrix,frame.out.trans fin.result⟩,
    Nat.add_le_add cost pay⟩
  intro i si scratch left right
  rw [frame.keep _ si scratch left right]
  have :=either d p q
  have :=shape.dest
  exact fin.keep _ si (by omega) (by omega) (by omega) (by omega)


theorem on_issue {bill:Bill} {t:WordAudit.Tick F P}
    (track:Tracked u x D) (paid:Debit a D y E bill) (issue:Issued u x bill D E t)
    (mj:j∈t.children) (L:Lines b pc (block pc stop miss) prog) (atPc:σ.pc.val=pc)
    (finish:Small b stop) (absent:Small b miss)
    (axesDeck:Deck σ 6 name (axes x) (axes x).length)
    (hi:Small b (index σ 8+(axes x).length))
    (bank:LowBank sc (grand u) z.book buf) (pin:Pinned z x name top)
    (orig:Ready sc u z)
    (shape:Shape σ cursor p q base g (grand u) (depth (6*grand u)) (chosen x j).length) :
    ∃k δ,t.key=some (k,δ) ∧
      (Resident sc u z x buf k j H name mapping c g top r w →
      index σ 16=name (Notify.entry x k) →
      ∃τ Y cost,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) cost ∧
        Notify.Answer τ stop miss (if grand u+j∈t.units
          then some (name ((qtile u x k).port (grand u+j))) else none) ∧
        Agenda.Frame σ τ p q (chosen x j).length ∧
        cost≤186*grand u+1+Notify.price (grand u) r w (depth (6*grand u)) (chosen x j).length) := by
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
      process (C:=C) (I:=I) L atPc finish absent resident shape entry axesDeck hi bank pin
        orig (a.before closed) trail.structural.2.2.2.1 sites valid child (Nat.le_trans cols room)
    exact ⟨τ,Y,cost,run,hit,frame,by omega⟩
  | _=>contradiction

#print axioms on_issue

#print axioms process

#print axioms Shape.receive
#print axioms Resident.equipped
end Foreign.Select
end WordAudit
