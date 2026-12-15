import WordAuditPairSons
import WordGaugeAwake
namespace WordAudit.Pairs.Scatter
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open PortEpoch.Physical.Sparse (bitReal doorBits)
open WordAudit.Foreign.Weave (response)
open WordAudit.Foreign.Notify (entry)
open WordOrbit.Address (axes)
open WordRAM WordRAM.Native WordRAM.Native.Low32
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {bill : Bill} {D E : Record}
  {b k d i j l N:Nat} {name:Nat→Nat} {M h:Mem b} {t:WordAudit.Tick F P} {δ:ParityPrice.Lex P}
local notation "Q" => (qtile u x k)

open Reopen (cabin cabin_iff)
open WordRAM.Native.Low32.Chrono.Tint (number)
theorem member (r:Realized sc u x k t): j∈t.children ↔ Child x.book j k:=by
  have dock:=Slice.docket r.pre.state.mounted.st r.pre.state.mounted.stock.cab
  rw [r.children,List.mem_filter,List.mem_reverse]
  exact ⟨fun ⟨mj,a⟩=>(asked dock r.sites.mem mj).mp a,
    fun ch=>⟨ch.key,(asked dock r.sites.mem ch.key).mpr ch⟩⟩

theorem classify (r:Realized sc u x k t) (on:x.book.sets k i=true) (nt:i≠x.book.tip k) :
    ((Q).key i=i/2 ∧ ∀ j∈t.children,cabin x.book j i=false) ∨
    ∃j∈t.children,cabin x.book j i=true ∧ (Q).key i=grand u+j := by
  have a:=r.pre.state
  have h:=a.mounted.st
  have mi:=h.rowOrder.mem_iff.mp (h.escrow.loc.scope _ r.sites.mem _ on)
  rcases r.sites.car i mi on nt with flat|⟨j,b⟩
  · refine .inl ⟨flat.keys _ rfl,?_⟩
    intro j mj
    have d:=(member r).mp mj
    have off:=flat.bare j (h.escrow.unique.mem_erase_iff.mpr ⟨d.ne,d.key⟩)
    have no:=Slice.noMark h d.key (r.sites.real (i:=i) (Doorway.realOfSmall flat.small))
    apply Bool.eq_false_iff.mpr
    intro yi
    rcases cabin_iff.mp yi with bad|eq
    · exact Bool.false_ne_true (off.symm.trans bad)
    exact no (Or.imp (fun z=>eq.trans z) (fun z=>eq.trans z) (PortOwnerView.direction x.book j))
  have y:=b.home _ b.owned
  have d:=h.splitCode r.sites.mem a.even a.mounted.stock.cab.top r.sites.car mi on nt
  rcases d with d|⟨l,d,e⟩
  · have small:=d.1
    rw [y.2.2] at small
    exact False.elim ((Nat.not_lt_of_ge (Nat.le_add_right (grand u) j)) small)
  have eq:=Nat.add_left_cancel (e.symm.trans y.2.2)
  exact .inr ⟨j,(member r).mpr (eq ▸ d),b.owned,y.2.2⟩

theorem unique (r:Realized sc u x k t) (mj:j∈t.children) (ml:l∈t.children)
    (a:cabin x.book j i=true) (h:cabin x.book l i=true):j=l:=by
  have v:=Slice.shell r.pre.state.mounted.st r.pre.state.mounted.stock.cab
  have f:=(member r).mp mj
  have d:=(member r).mp ml
  rcases v.comparable f.key d.key a h with z|z
  · exact ((f.direct _ d.key z d.below).resolve_right d.ne).symm
  exact (d.direct _ f.key z f.below).resolve_right f.ne

def code (u:Input F P) (w:Books P) (js:List Nat) (i:Nat):Nat:=
  match js.find? (fun j=>cabin w j i) with
  | none=>i/2
  | some j=>grand u+j

theorem price (r:Realized sc u x k t) (on:x.book.sets k i=true) (nt:i≠x.book.tip k):
    code u x.book t.children i=(Q).key i:=by
  have e:=classify r on nt
  unfold code
  cases f:t.children.find? (fun j=>cabin x.book j i) with
  | none =>
    rcases e with ⟨c,_⟩|⟨j,mj,y,_⟩
    · exact c.symm
    exact False.elim (List.find?_eq_none.mp f j mj y)
  | some j =>
    have mj:=List.mem_of_find?_eq_some f
    have on':cabin x.book j i=true:=List.find?_some (p:=fun l=>cabin x.book l i) f
    rcases e with ⟨_,n⟩|⟨l,ml,y,a⟩
    · exact False.elim (Bool.false_ne_true ((n _ mj).symm.trans on'))
    rw [unique r mj ml on' y,a]

variable {w:Books P} {js:List Nat}
theorem code_cons:code u w (j::js) i=if cabin w j i then grand u+j else code u w js i:=by
  cases y:cabin w j i <;> simp [code,y]

#print axioms price
end WordAudit.Pairs.Scatter

namespace WordAudit.Pairs.Scatter
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open PortEpoch.Physical.Sparse (bitReal doorBits)
open WordAudit.Foreign.Weave (response)
open WordAudit.Foreign.Notify (entry)
open WordOrbit.Address (axes)
open WordRAM WordRAM.Native WordRAM.Native.Low32
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {bill : Bill} {D E : Record}
  {b k d i j l N:Nat} {name:Nat→Nat} {M h:Mem b} {t:WordAudit.Tick F P} {δ:ParityPrice.Lex P}
local notation "Q" => (qtile u x k)

open Reopen (cabin cabin_iff)
open WordRAM.Native.Low32.Chrono.Tint (number)

open WordWide (lit)
open WordRAM.Native.Low32.Ingest (bit dir)
open WordRAM.Native.Low32.Chrono.Tint (Reads load iteE)
open WordAudit.Nest (Tabs Output)
open Build (at8 onChild pickLive Gets)
variable {ρ:Env b} {a' y' z':Mem b} {xs:List Nat} {g p d₀ n q:Nat} {e e₁:Expr} {v:Int}
variable {w:Books P} {js:List Nat} {rot:Bool}

def axis (rot:Bool):Expr:=
  let a:=Expr.add (.reg .outer) (.reg .outer)
  if rot then .add a (.reg .labels) else a

def ix (z:Nat) (rot:Bool):=z+z+rot.toNat

theorem address (c:Const ρ) (st:atReg ρ .outer d₀) (pos:Small b (ix d₀ rot)):
    Gets h ρ (axis rot) (ix d₀ rot):=by
  have p:Small b (d₀+d₀):=pos.down (by unfold ix;omega)
  have a:=Build.Gets.lift (h:=h) (.register st) (.register st) p
  cases rot
  · exact a
  exact a.lift (j:=1) (.register c.one) pos

def covered (e e₁:Expr):=Expr.load .gram (lit 7) e (.add e₁ (.reg .labels))

theorem shade (c:Const ρ) (t₀:Tabs h N w) (mj:j∈w.cs) (lt:i<N)
    (sm:Small b N) (one:Gets h ρ e j) (two:Gets h ρ e₁ i):
    Gets h ρ (covered e e₁) (bit (w.sets j i)):=by
  intro a f
  obtain ⟨_,z,le⟩:=one _ f
  obtain ⟨_,u,l⟩:=(two.lift (j:=1) (.register c.one) (sm.down lt)) _ f
  rw [←t₀.all.bits _ mj i lt,←f.block 7 (c.space.down (by decide)) _ (t₀.sm mj) (.inl (by decide))]
  exact ⟨_,.load (c.literal 7 (by decide)) z u,by
    change 15+_+_+1≤15+load e+load (.add e₁ (.reg .labels))+1;omega⟩

def own (e:Expr):Expr:=iteE (covered onChild e) (.reg .labels) (Chrono.Tint.eq e (pickLive onChild true))
def stepE (e:Expr):Expr:=iteE (own e) (.add (.add (.reg .terms) onChild) (.reg .labels)) (.reg .seen)
def loopE (e:Expr):Expr:=.fold .inner .seen (at8 24 .zero) (stepE e)

def rank (u:Input F P) (w:Books P) (ys:List Nat) (i:Nat):Nat:=
  ((ys.find? (fun j=>cabin w j i)).map (fun j=>grand u+j+1)).getD 0

theorem stepRank:rank u w (j::js) i=if cabin w j i then grand u+j+1 else rank u w js i:=by
  cases y:cabin w j i <;> simp [rank,y]

theorem atCut (c:Const ρ) (tabs:Tabs h N w) (stack:Output h js)
    (mj:j∈w.cs) (hit:js[p]?=some j) (lt:i<N) (sm:Small b N)
    (a:Gets h ρ e i) (off:atReg ρ .inner p) (key:atReg ρ .terms (grand u)) (hold:atReg ρ .seen n)
    (sz:Small b (grand u+j+1)):
    Gets h ρ (stepE e) (if cabin w j i then grand u+j+1 else n:Nat):=by
  have z:Gets h ρ onChild j:=(Build.Gets.register off).lane c (by decide) (by decide)
    (stack.values _ _ hit)
  have bud:Gets h ρ (pickLive onChild true) (w.stalk j):=z.link c tabs mj true
  have keep:=shade c tabs mj lt sm z a
  have bound:Small b (w.stalk j):=sm.down (by
    have:=tabs.sides _ mj
    unfold Books.stalk;split <;>omega)
  have owns:Gets h ρ (own e) (bit (cabin w j i)):=by
    intro y f
    have t:=keep _ f
    cases eq:w.sets j i <;> simp only [eq] at t
    · rw [Reopen.cabin,eq,Bool.false_or]
      exact t.yes (Reads.equal c (a _ f) (bud _ f) (sm.down (by omega)) bound)
    rw [Reopen.cabin,eq,Bool.true_or]
    exact t.no (by decide) (.reg c.one)
  have new:=((Build.Gets.register key).lift z (sz.down (by omega))).lift (j:=1) (.register c.one) sz
  intro y f
  apply (owns _ f).ite
  · intro on;rw [ite_eq_left on];exact new _ f
  intro no;rw [no,ite_eq_right (by decide)];exact .reg hold

#print axioms atCut
end WordAudit.Pairs.Scatter

namespace WordAudit.Pairs.Scatter
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open PortEpoch.Physical.Sparse (bitReal doorBits)
open WordAudit.Foreign.Weave (response)
open WordAudit.Foreign.Notify (entry)
open WordOrbit.Address (axes)
open WordRAM WordRAM.Native WordRAM.Native.Low32
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {bill : Bill} {D E : Record}
  {b k d i j l N:Nat} {name:Nat→Nat} {M h:Mem b} {t:WordAudit.Tick F P} {δ:ParityPrice.Lex P}
local notation "Q" => (qtile u x k)

open Reopen (cabin cabin_iff)
open WordRAM.Native.Low32.Chrono.Tint (number)

open WordWide (lit)
open WordRAM.Native.Low32.Ingest (bit dir)
open WordRAM.Native.Low32.Chrono.Tint (Reads load iteE)
open WordAudit.Nest (Tabs Output)
open Build (at8 onChild pickLive Gets)
variable {ρ:Env b} {a' y' z':Mem b} {xs:List Nat} {g p d₀ n q:Nat} {e e₁:Expr} {v:Int}
variable {w:Books P} {js:List Nat} {rot:Bool}

open Chrono.Tint
variable {A:List Nat} {B:Bool} {S:Frontline F P} {L:List Nat}

structure Table (h:Mem b) (N:Nat) (u:Input F P) (w:Books P) (js:List Nat):Prop where
  tabs:Tabs h N w
  stack:Output h js
  sub:∀j∈js,j∈w.cs
  room:∀j∈js,Small b (grand u+j+1)
  high:Small b N

theorem visits (tab:Table h N u w js) (c:Const ρ)
    (frm:Build.Frame h a') (st:atReg ρ .outer d₀) (key:atReg ρ .terms (grand u))
    (lt:ix d₀ rot<N) (n:Nat) (le:n≤js.length):
    ∃q,Iter a' ρ .inner .seen (stepE (axis rot)) n
      (rank u w (js.take n).reverse (ix d₀ rot)) q ∧ q≤1+1200*n:=by
  induction n with
  | zero=>exact ⟨_,.start,by decide⟩
  | succ n ih=>
    have mn:n<js.length:=le
    have sm:Small b n:=tab.stack.sm.down (Nat.le_of_lt mn)
    let id:=rank u w (js.take n).reverse (ix d₀ rot)
    obtain ⟨_,pre,fee⟩:=ih (by omega)
    have sid:Small b id:=by
      unfold id rank
      cases f:(js.take n).reverse.find? (fun j=>cabin w j (ix d₀ rot)) with
      | none=>exact small_zero
      | some j=>exact tab.room j (List.take_subset _ _ (List.mem_reverse.mp (List.mem_of_find?_eq_some f)))
    let env:=bind2 ρ .inner .seen n id
    have cn:Const env:=⟨saved c.one (by decide) (by decide),saved c.neg (by decide) (by decide),c.space⟩
    have idx:atReg env .outer d₀:=saved st (by decide) (by decide)
    have left:atReg env .inner n:=counter sm (by decide)
    have right:atReg env .seen id:=accumulator (nat_fits sid)
    have root:atReg env .terms (grand u):=saved key (by decide) (by decide)
    have ad:=address (h:=h) cn idx (tab.high.down (Nat.le_of_lt lt))
    have seen:=atCut cn tab.tabs tab.stack (tab.sub _ (List.getElem_mem mn)) (List.getElem?_eq_getElem mn)
      lt tab.high ad left root right (tab.room _ (List.getElem_mem mn))
    obtain ⟨_,ev,l⟩:=seen a' frm
    have : load (stepE (axis rot))≤1197:=by cases rot<;>decide
    rw [List.take_succ_eq_append_getElem mn,List.reverse_append,List.reverse_singleton,List.singleton_append,stepRank]
    exact ⟨_,.step pre sm (nat_fits sid) ev,by omega⟩

theorem scan (tab:Table h N u w js) (c:Const ρ)
    (frm:Build.Frame h a') (st:atReg ρ .outer d₀) (key:atReg ρ .terms (grand u))
    (lt:ix d₀ rot<N):
    ∃q,Eval a' ρ (loopE (axis rot)) (rank u w js.reverse (ix d₀ rot)) q ∧ q≤71+1200*js.length:=by
  have read:Eval a' ρ (at8 24 .zero) js.length 68:=by
    rw [←tab.stack.count,←frm.block 8 (c.space.down (by decide)) 24 (c.space.down (by decide)) (by decide) 0]
    exact .load (c.literal _ (by decide)) (c.literal _ (by decide)) zero_read
  obtain ⟨_,ev,l⟩:=visits tab c frm st key lt js.length (Nat.le_refl _)
  rw [List.take_length] at ev
  exact ⟨_,.fold read ev,by omega⟩

#print axioms scan
end WordAudit.Pairs.Scatter
