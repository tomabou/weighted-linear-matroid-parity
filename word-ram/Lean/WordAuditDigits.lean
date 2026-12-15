import WordPairMachine
import WordCPUSource
import WordAuditTick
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

open Reopen.Gauge (Settled)
open ParityRoute (code)
open PortEpoch.Physical.Sparse (requestDoor bitReal)
open PortChart.Exit.Doorway (Sites)
variable {tag:Nat→Nat→Int} {δ:Lex P}

theorem resolved (pre:Ready sc u x.pre) (mj:j∈x.book.cs)
    (left:i=x.book.tip j ∨ i∈x.routes j) (right:v=x.book.tip j ∨ v∈x.routes j)
    (aux:(H x.book i).aux=(H x.book v).aux) : i=v := by
  let w:=x.book
  have live:Settled sc u x.pre.line.desk.shelf w x.routes j:=pre.state.folios.stored j mj
  have d:Docket w:=Slice.docket pre.state.mounted.st pre.state.mounted.stock.cab
  have t : H w (w.tip j)=Reopen.Gauge.start w j:=d.fromTip mj
  obtain ⟨n,listed,norm,price⟩:=live.1.node
  have off:∀i∈x.routes j,(H w i).aux≠(H w (w.tip j)).aux:=by
    intro y my eq
    have use:=(listed _).mpr my
    have nz:=PortChartRebase.nonzero (norm _ use) (price _ use)
    apply nz
    change (H w y).aux-(Reopen.Gauge.start w j).aux=0
    rw [eq,t]
    grind
  rcases left with rfl|hi <;> rcases right with rfl|hv
  · rfl
  · exact False.elim (off _ hv aux.symm)
  · exact False.elim (off _ hi aux)
  have li:=(listed _).mpr hi
  have lv:=(listed _).mpr hv
  have fi:=n.good _ li
  have fv:=n.good _ lv
  have eq:code (n.tag i) (List.range (grand u))=code (n.tag v) (List.range (grand u)):=by
    apply ParityPriceDigits.inject sc
    rw [←price _ li,←price _ lv]
    change (_-_)+(_-_) = (_-_)+(_-_)
    simp only [show (H w i).aux=(H w v).aux from aux]
  apply n.sep i v li lv
  intro d
  by_cases hit:d∈List.range (grand u)
  · have := ParityRoute.recover fi.small fv.small fi.small fi.small _ (by rw [eq]) d hit
    omega
  have zi : n.tag i d=0 := Classical.byContradiction (fun ne=>hit (fi.used d ne).2.1)
  have zv : n.tag v d=0 := Classical.byContradiction (fun ne=>hit (fv.used d ne).2.1)
  exact zi.trans zv.symm

def destination (sc:Scalars P) (u:Input F P) (x:Sheet F P) (k j:Nat) :=
  let L:=bitReal sc u x.pre.line x.book k
  Slice.digits x.pre.line.desk.shelf.B (Slice.reals u x.book j (L.filter (x.book.sets j)))

theorem target_code (pre:Ready sc u x.pre)
    (sites:Sites pre.state k) (child:Child x.book j k)
    (sel:grand u+j∈(qtile u x k).units) :
    let i:=(qtile u x k).port (grand u+j)
    Enc sc (H x.book i-H x.book (x.book.tip j))
      (code (destination sc u x k j) (List.range (grand u))) := by
  intro i
  have h:=pre.state.mounted.st
  have cab:=pre.state.mounted.stock.cab
  have D:Docket x.pre.book:=Slice.docket h cab
  have v:=sites.lay
  have slot:=sites.slot child
  have mp:=(v.point sel).1
  rw [slot] at mp
  have mm:=Doorway.cutMatch v sel
  rw [slot] at mm
  obtain ⟨mem,on⟩:=List.mem_filter.mp mp
  have page:=Doorway.slice pre.state.toRoundInvariant sites.mem sites.pay
  have seen:=page.descSeen h sites.mem child.key child.below mem on
  have z:=page.subSlice h sites.mem cab child.key seen
  have pay:=z.code h child.key D pre.state.even pre.state.mounted.free mp mm
  have bits:=PortEpoch.Physical.Sparse.doorBits pre.state.toRoundInvariant sites.mem sites.pay
  rw [released_target pre.state.even bits j,←D.fromTip child.key] at pay
  exact pay


def grade (n:Nat) (f:Nat→Int) := code f (List.range n)

theorem real_tag (pre:Ready sc u x.pre) (sites:Sites pre.state k)
    (child:Child x.book j k) (src:Bids (grand u) sc x δ j tag) (mi:i∈chosen x j) :
    Enc sc (H x.book i-H x.book (x.book.tip j)) (grade (grand u) (tag i)) := by
  have tok:=(src i mi).2
  have on:=(List.mem_filter.mp mi).2
  rw [Bool.and_eq_true] at on
  have e:H (updated x δ) i-H (updated x δ) (x.book.tip j)=
      H x.book i-H x.book (x.book.tip j):=(sites.phase (δ:=δ) child on.1).2
  rw [e] at tok
  exact tok

theorem distinguish (pre:Ready sc u x.pre) (sites:Sites pre.state k)
    (child:Child x.book j k) (src:Bids (grand u) sc x δ j tag)
    (mi:i∈chosen x j) (mv:v∈chosen x j)
    (eq:grade (grand u) (tag i)=grade (grand u) (tag v)) : i=v := by
  have left:=real_tag pre sites child src mi
  have right:=real_tag pre sites child src mv
  have inside:∀a∈chosen x j,a=x.book.tip j ∨ a∈x.routes j:=by
    intro a ha
    have on:=(List.mem_filter.mp ha).2
    rw [Bool.and_eq_true] at on
    exact _root_.of_decide_eq_true on.2
  apply resolved pre child.key (inside _ mi) (inside _ mv)
  unfold Enc at left right
  rw [eq] at left
  have h:=left.trans right.symm
  change (_-_)+(_-_) = (_-_)+(_-_) at h
  grind

theorem digested (pre:Ready sc u x.pre)
    (axis:x.pre.line.desk.shelf.axes=x.line.desk.shelf.axes)
    (sites:Sites pre.state k) (child:Child x.book j k)
    (sel:grand u+j∈(qtile u x k).units)
    (off:x.book.sets j (x.pre.line.desk.s.entry (x.book.stalk k))=false)
    (src:Bids (grand u) sc x δ j tag) :
    let i:=(qtile u x k).port (grand u+j)
    i∈chosen x j ∧ grade (grand u) (tag i)=grade (grand u) (destination sc u x k j) := by
  intro i
  have p:=(sites.lay.point sel).1
  rw [sites.slot child] at p
  obtain ⟨mem,on⟩:=List.mem_filter.mp p
  have live:i∈x.line.desk.shelf.axes:=by
    rw [←axis]
    exact pre.state.mounted.st.rowOrder.mem_iff.mpr (sites.door.reach _ mem).1
  have elig:i∈chosen x j:=by
    apply List.mem_filter.mpr
    refine ⟨live,?_⟩
    rw [Bool.and_eq_true]
    exact ⟨on,decide_eq_true (sites.candidate child sel off)⟩
  have a:=real_tag pre sites child src elig
  have c:=target_code pre sites child sel
  exact ⟨elig,ParityPriceDigits.inject sc _ _ (a.symm.trans c)⟩


/-- Target coefficient is one bit mask, one owner mask and the current
orientation sign; no scalar value or parity page lookup is involved. -/
theorem target_cell (pre:Ready sc u x.pre) (mj:j∈x.book.cs)
    (k:Nat) (ri:i<grand u) :
    destination sc u x k j i =
      if 2*i∈bitReal sc u x.pre.line x.book k ∧ x.book.sets j (2*i)=true
      then ForestLine.coeff x.pre.line.desk.shelf.B i else 0 := by
  have raw:2*i∈ParityBud.ends (graph u):=_root_.of_decide_eq_true
    ((PortEpoch.Physical.Sparse.raw_iff pre.state.even _).mpr (by omega))
  have ne:2*i≠x.book.stalk j:=by
    intro eq
    apply Slice.noMark pre.state.mounted.st mj raw
    exact Or.imp (fun e=>eq.trans e) (fun e=>eq.trans e) (PortOwnerView.direction x.book j)
  simp only [destination,Slice.digits,Slice.mem_reals,raw,true_and,List.mem_cons,ne,false_or,List.mem_filter]

def bins (sc:Scalars P) (u:Input F P) (x:Sheet F P) (k j:Nat) (tag:Nat→Nat→Int) :=
  search (fun i=>grade (grand u) (tag i)) (grade (grand u) (destination sc u x k j))
    (FiveIndexCost.depth (6*grand u)) (chosen x j)

theorem binary (pre:Ready sc u x.pre)
    (axis:x.pre.line.desk.shelf.axes=x.line.desk.shelf.axes)
    (sites:Sites pre.state k) (child:Child x.book j k)
    (sel:grand u+j∈(qtile u x k).units)
    (off:x.book.sets j (x.pre.line.desk.s.entry (x.book.stalk k))=false)
    (src:Bids (grand u) sc x δ j tag) (a:Ready sc u x) (track:Tracked u x D) :
    let d:=FiveIndexCost.depth (6*grand u)
    let result:=bins sc u x k j tag
    result.1=some ((qtile u x k).port (grand u+j)) ∧
    result.2.1≤6*grand u*d ∧ result.2.2≤d+1 := by
  intro d result
  obtain ⟨_,act⟩:=track
  have size:(chosen x j).length≤6*grand u:=
    Nat.le_trans (List.length_filter_le _ _) (a.state.bounded act).2
  let f:=fun i=>grade (grand u) (tag i)
  let goal:=grade (grand u) (destination sc u x k j)
  obtain ⟨mem,same⟩:=digested pre axis sites child sel off src
  obtain ⟨ok,q,m⟩:=stable f goal d (chosen x j) (Nat.le_trans size room)
  refine ⟨ok.trans ?_,Nat.le_trans q (Nat.mul_le_mul_right _ size),m⟩
  cases e:(chosen x j).find? (matchKey f goal) with
  | none =>
    exact False.elim (List.find?_eq_none.mp e _ mem (decide_eq_true same))
  | some i =>
    have hit:=List.find?_some e
    have found:f i=goal:=_root_.of_decide_eq_true hit
    exact congrArg some (distinguish pre sites child src (List.mem_of_find?_eq_some e) mem
      (found.trans same.symm))


def masked (sc:Scalars P) (u:Input F P) (x:Sheet F P) (k j:Nat) (tag:Nat→Nat→Int) :=
  let g:=x.pre.line.desk.s.entry (x.book.stalk k)
  if !revealed sc u x k j then (none,0,0)
  else if x.book.sets j g then (some g,0,0)
  else bins sc u x k j tag

theorem opened {t:Tick F P} {b:Bill} (track:Tracked u x D)
    (paid:Debit a D y E b) (issue:Issued u x b D E t) (mj:j∈t.children) :
    ∃ k δ,t.key=some (k,δ) ∧ (∃tag,Bids (grand u) sc x δ j tag) ∧
    ∀tag,Bids (grand u) sc x δ j tag →
    let result:=masked sc u x k j tag
    let d:=FiveIndexCost.depth (6*grand u)
    result.1=(if grand u+j∈t.units then some ((qtile u x k).port (grand u+j)) else none) ∧
    result.2.1≤6*grand u*d ∧ result.2.2≤d+1 := by
  rcases issue.origin with ⟨rfl,_⟩|⟨k,δ,rfl,on,won,_,mask⟩
  · exact False.elim (List.not_mem_nil mj)
  obtain ⟨rev,checked⟩:=List.mem_filter.mp mj
  have child:=(mask j (List.mem_reverse.mp rev)).mp checked
  cases paid.event with
  | release closed trail clean same names evt cap old fee =>
    have sites:=Doorway.sites old evt same
    have eq:=Option.some.inj (old.selected.symm.trans won)
    subst k
    rename_i _ _ _ _ _ k
    let pre:=a.before closed
    refine ⟨_,δ,rfl,relative pre child.key δ,?_⟩
    intro tag src result d
    have act:=activate pre sites child
    by_cases hit:grand u+j∈(qtile u x k).units
    · have yes:=act.mpr hit
      refine (show result.1=some ((qtile u x k).port (grand u+j)) ∧
        result.2.1≤6*grand u*d ∧ result.2.2≤d+1 from ?_).imp
        (fun ok=>ok.trans (ite_eq_left hit).symm) (fun h=>h)
      unfold result
      simp only [masked,yes,Bool.not_true,Bool.false_eq_true,↓reduceIte]
      split
      next gate =>
        refine ⟨congrArg some ((sites.choose (δ:=δ) child hit).mp ?_),Nat.zero_le _,Nat.zero_le _⟩
        unfold Doorway.opens
        exact (ite_eq_left gate).mpr rfl
      next no =>
        exact binary pre trail.structural.2.2.2.1 sites child hit (Bool.eq_false_iff.mpr no)
          src a track
    have off:revealed sc u x k j=false:=Bool.eq_false_iff.mpr (fun h=>hit (act.mp h))
    refine ⟨Eq.trans ?_ (ite_eq_right hit).symm,?_,?_⟩ <;> simp [result,masked,off]
  | _ => contradiction

#print axioms opened
#print axioms binary
#print axioms target_cell
#print axioms digested
#print axioms target_code
end WordAudit
