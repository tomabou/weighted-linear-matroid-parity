import WordGaugePay
namespace WordOrbit.Parent
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open PortLedger (Record)
open Reopen WordRelative.Source WordOrbit.Packed
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7400
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P} {T : TensorBlocks.Table}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}
  {s v : Frontline F P} {w W : Books P} {i j k d t n r : Nat} {c : Cutout}

open BoardCalendar BoardWalk
variable {N p e : Nat} {g h : Book P} {prev : Nat→Nat} {A : Desk F P}
  {pool : Nat→Roster} {q : Tiles} {xs : Legs} {l : Log F P}
open RebuildMove (bud)
open PortBill (physical)
variable {δ : Lex P}
set_option maxHeartbeats 5600000
theorem release {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {z : Pocket F P}
    {st : RoundState sc u s w routes storage}
    (tr : st.Release l δ t d k z) (same : l.desk=s.desk) (room : ∀i∈s.desk.shelf.axes,i<N) :
    ∃a:Agenda,Valid N s.desk.s z.result.front.desk.s a ∧ a.write.length≤N+1 := by
  have h:=st.mounted.st
  have words := (st.prior.main.read h.escrow.toNetwork h.ports).words
  obtain ⟨v,_⟩ := h.throughSigned tr.mature.1 tr.mature.2.1 st.mounted.stock.cab words
  let notes:=signedNotes s.desk s.mark (indexWords s w storage)
  let D:=bud h.board.w k
  let L:=notes.I D
  have bound:D<N:=room _ (h.armed.ready.live.live (h.flag tr.mature.1 tr.mature.2.1).2)
  have sub:L⊆List.range N:=fun i m=>List.mem_range.mpr (room _ (h.rowOrder.mem_iff.mpr (v.reach i m).1))
  have len:L.length≤N:=Nat.le_trans (ParityDefect.subset_bound v.nd sub) (Nat.le_of_eq List.length_range)
  have take:=tr.cash
  simp only [Station.pull,tr.selected,dite_eq_left tr.mature.1,Option.some.injEq] at take
  rw [←take]
  exact withPages h bound same len

theorem event (step : Debit a D y E b) (room : ∀i∈x.line.desk.shelf.axes,i<N) :
    ∃s:Agenda,Valid N x.line.desk.s y.line.desk.s s ∧ s.write.length≤N+1 := by
  have v:=a.state.mounted.st.armed.ready
  have stay : ∀i,x.line.desk.s.g.role i=.plus→i<N:=fun _ h=>room _ (v.live.live h)
  have foldAt (i j t d : Nat) (hit : x.line.desk.meet=some (i,j))
      (same : x.line.desk.ancestorAt i=x.line.desk.ancestorAt j) :
      ∃s:Agenda,Valid N x.line.desk.s (x.line.fuseAt i j t d).desk.s s ∧ s.write.length≤N+1 := by
    obtain ⟨s,h,len⟩:=join (t:=t) (d:=d) (v.live.routed v.active hit (v.live.forkRead hit same)) stay
    exact ⟨s,h,by omega⟩
  cases step.event with
  | edit sel _ =>
    unfold Frontline.next at sel
    split at sel
    next i j hit =>
      split at sel
      next same=>cases Option.some.inj sel;exact foldAt i j _ _ hit same
      contradiction
    next =>
      split at sel
      next i j _=>cases Option.some.inj sel;exact ⟨_,rise _,Nat.succ_le_succ (Nat.zero_le _)⟩
      contradiction
  | join hit same _ _=>exact foldAt _ _ _ _ hit same
  | rise _ _=>exact ⟨_,rise _,Nat.succ_le_succ (Nat.zero_le _)⟩
  | @pulse δ _ trail _ _ =>
    change ∃s:Agenda,Valid N x.line.desk.s x.pre.line.desk.s s ∧ _
    rw [trail.structural.1];exact ⟨_,stop _ _,Nat.zero_le _⟩
  | release _ trail _ same _ _ _ old _ =>
    have perm:=trail.structural.2.2.2.1
    obtain ⟨s,h,len⟩:=release old same (N:=N) (by rw [perm];exact room)
    rw [trail.structural.1] at h
    exact ⟨s,h,len⟩
#print axioms event
end WordOrbit.Parent
