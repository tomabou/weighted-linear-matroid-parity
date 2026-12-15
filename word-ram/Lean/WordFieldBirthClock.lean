import WordFieldBirthSource
namespace WordOrbit.Raw.Birth
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7400
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P} {T:TensorBlocks.Table}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}
open ParityGuard (Role move)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
variable {s v : Frontline F P} {w : Books P} {i j k d t r : Nat} {δ : ParityPrice.Lex P} {c : Cutout}
open WordOrbit.Address (axes)
open WordSize (now)
open ParityBud BoardCalendar BoardWalk
open WordRelative.Source WordRelative


open WordRAM.Native.Centers (axisPrice chargeBook tinyTip tinyPrice dk)
open WordRAM.Native.Low32.Flat (key key_mem top)
open WordAudit.Anchor (ascend atChild Tight)
open WordRelative.Signed (Tiny)
open Affine (oldTip oldTip_exact)

theorem pulse (a:Ready sc u x) (m:x.line.desk.meet=some (i,j)):Tiny sc u 4 (now x):=by
  have live:=a.state.mounted.st.armed.ready.live
  obtain ⟨⟨_,l,r⟩,sum,_⟩:=live.found m
  obtain ⟨tag,bound⟩:=WordRelative.crossing (δ:=0) live.book ⟨i,l⟩ ⟨j,r⟩ (by rw [sum];grind)
  rw [a.state.folios.correspon.labels,show x.line.desk.s.origin-0=x.line.desk.s.origin by grind] at tag
  exact ⟨_,tag,bound⟩

theorem falling (a:Ready sc u x) (pay:Mature x.line x.book δ k) :
    Tiny sc u 8 (now x-δ) ∧ Tiny sc u 4 (offset x (bud x.book k)+(now x-δ)):=by
  obtain ⟨g,t,r⟩:=WordRelative.cap a.state pay
  rw [a.state.folios.correspon.labels] at t
  have st:=a.state.mounted.st
  obtain ⟨mk,fall,due⟩:=pay
  have tag:x.line.mark (x.line.desk.s.g.block (bud x.book k))=some (bud x.book k) ∧
      x.line.desk.s.g.role (bud x.book k)=.plus:=st.flag mk fall
  have h:=naked st tag.2 tag.1
  have sum:x.book.p (bud x.book k)+x.book.p (tip x.book k)=x.book.q k:=by
    have e:=st.escrow.due k mk
    unfold bud tip
    split <;> grind
  refine ⟨⟨g,t,r⟩,?_⟩
  rw [offset,now,h,show x.book.p (bud x.book k)-x.line.desk.s.origin+
        (x.line.desk.s.origin-δ)= -x.book.p (tip x.book k) by grind only]
  exact (tinyPrice a mk).neg

theorem noRise (st:Station sc u s w) (hit:s.desk.discover=some (j,k))
    (pos:(s.rising j k).desk.s.g.role i=.plus)
    (off:s.desk.s.g.role i≠.plus) (active:s.desk.s.g.role i≠.idle):False:=by
  have t:=(rise st hit pos off).2.1.resolve_right active
  obtain ⟨_,_,idle,_,edge⟩:=st.armed.ready.live.discovered hit
  have on:=(Shelf.places st.armed.ready.live.sparse edge).2
  obtain ⟨l,p,q⟩:=st.armed.ready.live.active _ t
  have away:=st.armed.ready.live.idle _ on idle l p
  change (s.desk.s.wake _ j k).g.role i=_ at pos
  simp only [Book.wake,ite_eq_right (show s.desk.s.g.block i≠s.desk.s.g.block k from
    fun e=>away (q.trans e))] at pos
  contradiction

def Clock (sc:Scalars P) (u:Input F P) (s:Frontline F P) (i:Nat) (o:ParityPrice.Lex P) :=
  Tiny sc u 4 o ∨ (Tiny sc u 8 o ∧ ∃d,s.mark (s.desk.s.g.block i)=some d ∧ s.desk.s.g.role d=.plus ∧
    Tiny sc u 4 (s.desk.s.g.h d-s.desk.s.origin+o))

theorem clock (tr:Debit a D y E b) (pos:y.line.desk.s.g.role i=.plus)
    (off:x.line.desk.s.g.role i≠.plus) (active:x.line.desk.s.g.role i≠.idle):
    Clock sc u x.line i (now y):=by
  have st:=a.state.mounted.st
  cases tr.event with
  | edit e _=>
    have eq:=(WordRelative.edit st e).origin
    left
    simp only [now,Sheet.next];rw [eq,show x.line.desk.s.origin-0=x.line.desk.s.origin by grind]
    cases hit:x.line.desk.meet with
    | none=>
      unfold Frontline.next at e
      rw [hit] at e
      cases g:x.line.desk.discover with
      | none=>simp [g] at e
      | some pair=>
        obtain ⟨j,k⟩:=pair
        simp only [g,Option.some.injEq] at e
        simp only [Sheet.next] at pos
        rw [←e] at pos
        exact False.elim (noRise st g pos off active)
    | some pair=>obtain ⟨j,k⟩:=pair;exact pulse a hit
  | @join j k t d _ hit _ fr _=>
    have eq:=(WordRelative.responded st fr (x.line.desk.route x.line.mark (x.line.desk.indexedFork j k))).origin
    left
    change Tiny sc u 4 ((x.line.desk.route _ _).apply _ _ _ _).s.origin
    rw [eq,show x.line.desk.s.origin-0=x.line.desk.s.origin by grind]
    exact pulse a hit
  | rise _ hit=>exact False.elim (noRise st hit pos off active)
  | pulse _ trail _ _=>
    change x.pre.line.desk.s.g.role i=_ at pos
    rw [trail.structural.1] at pos
    contradiction
  | @release δ l q t d k E closed trail clean same names evt cap old paid=>
    have ready:=a.before closed
    let D:=bud x.pre.book k
    have w:=ready.state.mounted.st
    obtain ⟨e,m,_,ax,_⟩:=trail.structural
    have price:=(WordRelative.release old evt same names).origin
    obtain ⟨fee,extra⟩:=falling ready old.mature
    obtain ⟨mi,_⟩:=opening old evt same names pos (by rw [e];exact off)
    have block:x.pre.line.desk.s.g.block i=x.pre.line.desk.s.g.block D:=by
      apply Classical.byContradiction
      intro bad
      have h:=(outside old evt same names i mi bad).2.symm.trans pos
      rw [e] at h;contradiction
    have tag:x.pre.line.mark (x.pre.line.desk.s.g.block D)=some D ∧
      x.pre.line.desk.s.g.role D=.plus:=w.flag old.mature.1 old.mature.2.1
    right
    change Tiny sc u 8 q.result.front.desk.s.origin ∧ _
    change Tiny sc u 4 (x.pre.line.desk.s.g.h D-x.pre.line.desk.s.origin+
      (x.pre.line.desk.s.origin-δ)) at extra
    refine ⟨by rw [price];exact fee,D,by rw [←m,←e,block,tag.1],by rw [←e];exact tag.2,?_⟩
    change Tiny sc u 4 (x.line.desk.s.g.h D-x.line.desk.s.origin+q.result.front.desk.s.origin)
    rw [price,←e];exact extra

#print axioms clock
end WordOrbit.Raw.Birth
