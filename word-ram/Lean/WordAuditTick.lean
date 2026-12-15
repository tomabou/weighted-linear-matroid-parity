import WordAuditChoice
import WordAuditKey
import WordRegisters
import WordSourceDriver
import WordAuditScan
import WordAuditRead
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
open WordOrbit (Invoice Chain slots)
open WordRelative.Source (Phase Journal contactAt)
open FiveIndexCost (depth)
variable {ts : List (Tick F P)} {ls : List (Invoice F P)}
  {c0 : Cursor sc u}

open Reopen.Gauge.Heritage (Child)
open BoardWalk
open PortEpoch.Physical.Sparse (requestDoor)

theorem find_only {l : List Nat} {p : Nat→Bool} {i:Nat} (mem:i∈l) (only:∀j,p j=true ↔ j=i) :
    l.find? p=some i := by
  cases e:l.find? p with
  | none => exact False.elim (List.find?_eq_none.mp e i mem ((only _).mpr rfl))
  | some j => exact congrArg some ((only _).mp (List.find?_some e))

def qtile (u:Input F P) (x:Sheet F P) (k:Nat) :=
  tileRequest u x.pre.line x.book x.routes x.pages k

theorem row_winner {j k:Nat} (δ:Lex P) (track:Tracked u x D) (a:Ready sc u x)
    (pre:Ready sc u x.pre)
    (axis:x.pre.line.desk.shelf.axes=x.line.desk.shelf.axes)
    (sites:Doorway.Sites pre.state k) (child:Child x.book j k)
    (selected:grand u+j∈(qtile u x k).units) :
    (rowJob u (due u x k δ) j).1=some ((qtile u x k).port (grand u+j)) := by
  let pt:=(qtile u x k).port (grand u+j)
  let s:=x.pre.line
  let w:=x.book
  let L:=requestDoor s w x.pages k
  let T:=Slice.reals u w j (L.filter (w.sets j))
  let g:=s.desk.s.entry (w.stalk k)
  let W:=w.tick s.desk s.mark δ
  have hit:pt∈L:=by
    have p:=(sites.lay.point selected).1
    rw [sites.slot child] at p
    exact (List.mem_filter.mp p).1
  have live:pt∈x.line.desk.shelf.axes:=by
    rw [←axis]
    exact pre.state.mounted.st.rowOrder.mem_iff.mpr (sites.door.reach _ hit).1
  obtain ⟨match₀,ok,_⟩:=actualDoor track a j (w.tip j) g W T
  refine match₀.trans (find_only live ?_)
  intro i
  rw [ok]
  exact sites.choose (δ:=δ) child selected

theorem at_issue {j:Nat} {t:Tick F P}
    (track:Tracked u x D) (paid:Debit a D y E b) (issue:Issued u x b D E t)
    (mj:j∈t.children) (selected:grand u+j∈t.units) :
    ∃ k δ,t.key=some (k,δ) ∧
      (priceJob sc u t j).1=some ((qtile u x k).port (grand u+j)) := by
  have dec:=decoded paid issue
  rcases issue.origin with ⟨rfl,_⟩|⟨k,δ,rfl,on,won,_,mask⟩
  · exact False.elim (List.not_mem_nil mj)
  obtain ⟨rev,checked⟩:=List.mem_filter.mp mj
  have child:=(mask j (List.mem_reverse.mp rev)).mp checked
  refine ⟨k,δ,rfl,?_⟩
  cases paid.event with
  | release closed trail clean same names evt cap old fee =>
    have sites:=Doorway.sites old evt same
    have eq:=Option.some.inj (old.selected.symm.trans won)
    subst k
    rw [priced a.state.even _ _ dec]
    exact row_winner δ track a (a.before closed) trail.structural.2.2.2.1 sites child selected
  | _ => contradiction


open PortEpoch.Physical.Sparse (bitReal)
def revealed (sc:Scalars P) (u:Input F P) (x:Sheet F P) (k j:Nat) :=
  (bitReal sc u x.pre.line x.book k).any (x.book.sets j)

theorem activate {j k:Nat} (pre:Ready sc u x.pre)
    (sites:Doorway.Sites pre.state k) (child:Child x.book j k) :
    revealed sc u x k j=true ↔ grand u+j∈(qtile u x k).units := by
  let w:=x.book
  have dock:Reopen.Gauge.Docket w:=Slice.docket pre.state.mounted.st pre.state.mounted.stock.cab
  have core:w.sets k (Reopen.tip w j)=true:=child.below _ (dock.both child.key).1
  have eq:w.sets k (w.link j).1=w.sets k (w.link j).2:=by
    apply Classical.byContradiction
    intro h
    exact child.ne ((dock.own _ sites.mem _ child.key).mp h).symm
  have both:w.sets k (w.link j).1=true ∧ w.sets k (w.link j).2=true:=by
    unfold Reopen.tip at core;split at core <;> grind only
  have page:=PortEpoch.Physical.Sparse.doorBits pre.state.toRoundInvariant sites.mem sites.pay
  have c:=page.child j child.key both.1 both.2
  refine Iff.trans ?_ (sites.selected child).symm
  rcases PortOwnerView.direction w j with h|h
  · exact (h.symm ▸ c.1).symm
  exact (h.symm ▸ c.2).symm

def lookupChild (sc:Scalars P) (u:Input F P) (t:Tick F P) (j:Nat) :=
  if revealed sc u t.base (t.key.getD (0,0)).1 j then (priceJob sc u t j).1 else none

theorem exact_child {j:Nat} {t:Tick F P}
    (track:Tracked u x D) (paid:Debit a D y E b) (issue:Issued u x b D E t)
    (mj:j∈t.children) :
    ∃ k δ,t.key=some (k,δ) ∧
      lookupChild sc u t j =
        if grand u+j∈t.units then some ((qtile u x k).port (grand u+j)) else none := by
  have dec:=decoded paid issue
  rcases issue.origin with ⟨rfl,_⟩|⟨k,δ,rfl,on,won,_,mask⟩
  · exact False.elim (List.not_mem_nil mj)
  obtain ⟨rev,checked⟩:=List.mem_filter.mp mj
  have child:=(mask j (List.mem_reverse.mp rev)).mp checked
  refine ⟨k,δ,rfl,?_⟩
  cases paid.event with
  | release closed trail clean same names evt cap old fee =>
    have sites:=Doorway.sites old evt same
    have eq:=Option.some.inj (old.selected.symm.trans won)
    subst k
    unfold lookupChild
    split
    next test =>
      have seen:=(activate (a.before closed) sites child).mp test
      refine Eq.trans ?_ (ite_eq_left seen).symm
      rw [priced a.state.even _ _ dec]
      exact row_winner δ track a (a.before closed) trail.structural.2.2.2.1 sites child seen
    next no =>
      exact (ite_eq_right (fun hit=>no ((activate (a.before closed) sites child).mpr hit))).symm
  | _ => contradiction


open WordRAM (insertCost queryCost)
open WordRAM.Native (eventSlots)
open WordOrbit (jobs)

theorem registrations (v:Invoice F P) (d:Nat) :
    (WordOrbit.jobs v d).length≤(8+6*d)*eventSlots v := by
  have t:=WordOrbit.total [v] d
  simp only [WordOrbit.slots,List.flatMap_cons,List.flatMap_nil,List.append_nil,WordOrbit.clocks,
      WordOrbit.covered,WordOrbit.exposed,WordOrbit.marked,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,Nat.add_zero] at t
  rw [t]
  simp only [eventSlots,Nat.mul_add,Nat.mul_one,Nat.add_mul,Nat.mul_assoc]
  omega

/-- This ledger uses the actual two-tag query kernel and one opening for
each selected or unselected child. A dense pass is measured in coordinate
units, not a unit-time assumption for dense operations. -/
def opening (sc:Scalars P) (u:Input F P) (t:Tick F P) (r w:Nat) :=
  let ys:=t.children.map (priceJob sc u t)
  probes ys*queryCost r w 2 + dense ys*grand u

def lane (n r w:Nat) :=
  (6*n*depth (6*n))*queryCost r w 2 + (depth (6*n)+2)*n

theorem quote {t:Tick F P} (track:Tracked u x D) (paid:Debit a D y E b)
    (issue:Issued u x b D E t) (r w:Nat) :
    opening sc u t r w≤t.children.length*lane (grand u) r w := by
  let ys:=t.children.map (rowJob u t)
  have eq:=single paid issue
  have size:ys.length=t.children.length:=List.length_map _
  have base:Tracked u t.base D:=by rw [issue.whereAt];exact track
  have ok:Ready sc u t.base:=by rw [issue.whereAt];exact a
  have each:∀z∈ys,z.2.1≤6*grand u*depth (6*grand u) ∧ z.2.2≤depth (6*grand u)+1:=by
    intro z hz
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp hz
    exact row_bound t j base ok
  have q:=sum_cap (fun z=>z.2.1) ys _ (fun z hz=>(each z hz).1)
  have d:=sum_cap (fun z=>z.2.2+1) ys _ (fun z hz=>Nat.succ_le_succ (each z hz).2)
  unfold opening
  rw [eq,←size,lane,Nat.mul_add,←Nat.mul_assoc ys.length _ (queryCost ..),←Nat.mul_assoc ys.length _ (grand u)]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ q) (Nat.mul_le_mul_right _ d)

def receipt (u:Input F P) (sc:Scalars P) (v:Invoice F P) (d r w m k:Nat) :=
  opening sc u v.tick r w + (WordOrbit.jobs v d).length*insertCost r w m k

def rate (n d r w m k:Nat) :=
  lane n r w + (8+6*d)*insertCost r w m k

theorem tick_debit {v:Invoice F P} (track:Tracked u x D) (paid:Debit a D y E b)
    (issue:Issued u x b D E v.tick) (d r w m k:Nat) :
    receipt u sc v d r w m k ≤ rate (grand u) d r w m k * eventSlots v := by
  have q:=quote track paid issue r w
  have j:=registrations v d
  have cap:v.tick.children.length≤eventSlots v:=by unfold eventSlots;omega
  unfold receipt rate
  rw [Nat.mul_comm _ (eventSlots v),Nat.mul_add,←Nat.mul_assoc (eventSlots v) _ (insertCost ..),
    Nat.mul_comm (eventSlots v) (8+6*d)]
  exact Nat.add_le_add (Nat.le_trans q (Nat.mul_le_mul_right _ cap))
    (Nat.mul_le_mul_right _ j)


theorem chain_debit (p:Chain a D y E bs ts ls) (track:Tracked u x D) (d r w m k:Nat) :
    (ls.map (fun v=>receipt u sc v d r w m k)).sum ≤
      rate (grand u) d r w m k * WordRAM.Native.slots ls := by
  induction p with
  | stop => simp [WordRAM.Native.slots,WordOrbit.clocks,WordOrbit.covered,
      WordOrbit.exposed,WordOrbit.marked]
  | cons _ paid issue _ _ _ _ ih =>
    rw [List.map_cons,List.sum_cons,WordRAM.Native.slots_cons,Nat.mul_add]
    exact Nat.add_le_add (tick_debit track paid issue d r w m k) (ih paid.next)

theorem per_phase (ph:Phase c0 ls) (d r w m k:Nat) :
    (ls.map (fun v=>receipt u sc v d r w m k)).sum ≤
      rate (grand u) d r w m k * (76*grand u) := by
  obtain ⟨D,E,bs,ts,track,p⟩:=ph.trace
  refine Nat.le_trans (chain_debit p track d r w m k) (Nat.mul_le_mul_left _ ?_)
  have h:=ph.bound
  unfold WordRAM.Native.slots
  omega

#print axioms per_phase
#print axioms tick_debit
#print axioms exact_child
#print axioms at_issue
end WordAudit
