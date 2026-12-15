import WordAuditBroadcast
import WordAuditFill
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

def padded (pc stop miss:Nat) :=
  loop pc (pc+9) ++ (fill (pc+9) (pc+13) ++ Notify.moduleAt (pc+13) stop miss)

theorem reusable (L:Lines b pc (padded pc stop miss) prog) (atPc:σ.pc.val=pc)
    (finish:Small b stop) (absent:Small b miss)
    (resident:Resident sc u z x buf k j H name mapping c g top r w)
    (shape:Shape σ cursor p q base g (grand u) d (2^d))
    (low:22<index σ 8) (seed:index σ 21=index σ 8) (last:index σ 22=index σ 8+2^d)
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
      Agenda.Frame σ τ p q (2^d) ∧
      cost≤31*(axes x).length+1+(4*(2^d)+1)+Notify.price (grand u) r w d (2^d) := by
  unfold padded at L
  have lim:Small b (pc+64):=L.cap
  obtain ⟨select,tail⟩:=Notify.segments L
  obtain ⟨finishFill,call⟩:=Notify.segments tail
  have startOK:Small b (pc+9):=lim.down (by omega)
  have lo:10<index σ 8:=by omega
  obtain ⟨s,T,first,read,filtered,clean,cost⟩:=
    prepare (C:=C) (I:=I) select atPc startOK resident.page resident.regs axesDeck (fun _ h=>h) lo hi
  have prior:Done σ s (pc+9) (chosen x j).length name (chosen x j):=filtered
  obtain ⟨v,ys,_,ev,exactLen,sameSet,fin,price⟩:=
    promote (H:=T) (C:=C) (I:=I) finishFill (lim.down (show pc+13≤pc+64 by omega))
      prior (page_live pre child.key resident.page) low seed last size
  have shape':Shape σ cursor p q base g (grand u) d ys.length:=by rw [exactLen];exact shape
  obtain ⟨deck,ret⟩:=shape'.receive fin (lim.down (by omega))
  have after:=resident.survives clean
  have src:=Anchor.anchored orig bank pin.roots pre sites valid child (0:Lex P)
  have door:Notify.Wide sc u x k j v T name (bid z buf (grand u) x j) mapping
      c g top (axes z).length r w (pc+13) cursor p q base d (matrix z buf (grand u) mapping) ys:=
    ⟨fin.endPC,shape.directory.hi.down (by have:=shape.root;omega),ret.trans entry,deck,
      after.equipped pin orig pre sites valid child,after.masks,after.panel⟩
  obtain ⟨τ,Y,t,run,hit,frame,pay⟩:=
    Notify.broadcast (C:=C) (I:=I) (pc:=pc+13) call finish absent pre axis sites child src sameSet (Nat.le_of_eq exactLen) door
  rw [exactLen] at frame pay
  refine ⟨τ,Y,_,(read.append ev).append run,hit,⟨?_,frame.data.trans fin.matrix,frame.out.trans fin.result⟩,
    Nat.add_le_add (Nat.add_le_add cost price) pay⟩
  intro i si scratch left right
  rw [frame.keep _ si scratch left right]
  have :=either d p q
  have :=shape.dest
  rw [exactLen] at fin
  exact fin.keep _ si (by omega) (by omega) (by omega) (by omega)


theorem padded_issue {bill:Bill} {t:WordAudit.Tick F P}
    (track:Tracked u x D) (paid:Debit a D y E bill) (issue:Issued u x bill D E t)
    (mj:j∈t.children) (L:Lines b pc (padded pc stop miss) prog) (atPc:σ.pc.val=pc)
    (finish:Small b stop) (absent:Small b miss)
    (axesDeck:Deck σ 6 name (axes x) (axes x).length)
    (hi:Small b (index σ 8+(axes x).length))
    (bank:LowBank sc (grand u) z.book buf) (pin:Pinned z x name top)
    (orig:Ready sc u z)
    (low:22<index σ 8) (seed:index σ 21=index σ 8) (last:index σ 22=index σ 8+2^depth (6*grand u))
    (shape:Shape σ cursor p q base g (grand u) (depth (6*grand u)) (2^depth (6*grand u))) :
    ∃k δ,t.key=some (k,δ) ∧
      (Resident sc u z x buf k j H name mapping c g top r w →
      index σ 16=name (Notify.entry x k) →
      ∃τ Y cost,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) cost ∧
        Notify.Answer τ stop miss (if grand u+j∈t.units
          then some (name ((qtile u x k).port (grand u+j))) else none) ∧
        Agenda.Frame σ τ p q (2^depth (6*grand u)) ∧
        cost≤186*grand u+1+(4*(2^depth (6*grand u))+1)+Notify.price (grand u) r w (depth (6*grand u)) (2^depth (6*grand u))) := by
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
      reusable (C:=C) (I:=I) L atPc finish absent resident shape low seed last entry axesDeck hi bank pin
        orig (a.before closed) trail.structural.2.2.2.1 sites valid child (Nat.le_trans cols room)
    exact ⟨τ,Y,cost,run,hit,frame,by omega⟩
  | _=>contradiction

/-- Any release preserves the complete shape-only tapes. Only the two
working cursors need to be reset by the caller. -/
theorem Shape.rearm (h:Shape σ cursor p q base g n d v)
    (run:Agenda.Frame σ τ p q v)
    (head:index τ 11=cursor) (seed:index τ 8=Agenda.seed d p q) :
    Shape τ cursor p q base g n d v := by
  have lo:=h.pStart
  have hi:=h.qStart
  have hold (i:Nat) (lt:i≤16) (ok:i<6 ∨ 11<i) : index τ i=index σ i :=
    run.keep i (h.directory.hi.down (by have:=h.root;omega)) ok
      (.inl (by omega)) (.inl (by omega))
  refine ⟨⟨h.prepare.lo,h.prepare.hi,head,?_⟩,
    (hold 12 (by decide) (.inr (by decide))).trans h.limit,h.region,
    ⟨h.directory.lo,h.directory.hi,?_⟩,h.root,h.disjoint,
    (hold 2 (by decide) (.inl (by decide))).trans h.empty,
    (hold 13 (by decide) (.inr (by decide))).trans h.row,
    (hold 14 (by decide) (.inr (by decide))).trans h.parent,
    (hold 15 (by decide) (.inr (by decide))).trans h.count,seed,lo,hi⟩
  · intro i j hit
    have bound:i<(Agenda.agenda d p q v).length:=(List.getElem?_eq_some_iff.mp hit).choose
    have top:=h.prepare.lo
    have left:=h.region.left
    have right:=h.region.right
    exact (run.keep _ (h.prepare.hi.down (by omega)) (.inr (by omega))
      (.inl (by omega)) (.inl (by omega))).trans (h.prepare.cells _ _ hit)
  intro i j hit
  have bound:i<(Bisect.tree d q v base).length:=(List.getElem?_eq_some_iff.mp hit).choose
  have top:=h.root
  obtain ⟨left,right⟩:=h.disjoint
  exact (run.keep _ (h.directory.hi.down (by omega)) (.inr (by omega))
    (.inl (by omega)) (.inl (by omega))).trans (h.directory.cells _ _ hit)

#print axioms Shape.rearm
#print axioms padded_issue

#print axioms reusable


end Foreign.Select
end WordAudit
