import PortPackSpine
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PortTwin
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live Returned)
open PortGauge.Deck (Gap Guard Anchor Saved Changes Still Focus Source Copy key steer steerFee)
open StencilGaugeLane (flags)
open ParityPeelPass (Gate)
open ParityInstall (Tags write build)
open PortChart.Replay (Untouched)
set_option maxHeartbeats 1900000
set_option maxRecDepth 6300
set_option linter.unusedSectionVars false

variable {F P : Type} {u : Input F P} {t : Table} {x y z : Ctrl F P}
    {N M A J E k i j n : Nat} {ps : List (Gate Nat)} {p : Gate Nat}
    {a : Tags Nat} {m : Nat→Nat} {s s₁ s₂ : Store F} {l : Nat}
    {col rev : Bool}


namespace Masks
open PortChart.Exit (Harvest Books)
open ForestLine.Executable (Desk Proposal)
open PortGauge.Reroll (control)
open PortTwin.Seed (scratch)
open PortClipVacant (Pair Zero)
variable {h : Harvest F P} {w : Books P} {v b d r T U B Z H D N₀ W Q : Nat}
  {keys L X Y : List Nat} {g : Nat→Bool}
open PortRoster (Roster Encoded Shows Slot)
variable {r₀ : Roster} {T₀ : Nat}
open PortChart.Replay (hop jumped hopRun)

variable {E₀ : Nat}
variable {freshen : Bool} {p₀ : Nat×Nat}
variable {J' D' J₁ D₁ : Nat} {f : Nat→Gate Nat}
open PortGauge.Trim (Placement Words)
open ParityPrice (Lex)
variable {reg : PortGauge.Trim.Region} {chart : Proposal F (Lex P)}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
open PortChart (Labels)
open PortPivot (Bid)
open PortPrefix (Book)
open PortLedger (Record)
open PortWalkPath (Prepared)
open BoardCalendar (Log)
open PortBill (lines)
open PortTrace (Schedule)
variable {q : Log F P} {e : Record} {S : Labels} {v₀ : Book F P}
  {q₀ : Bid} {pool : List Nat}
open PortGauge.Trim
open PeelArray (Block)
open PortRoster.Picks (selected)

open PortChart.Exit (rack reserve graph roster)
open ParityLayout (dr dc)
open ForestLine.Executable (Shelf)

open PortRoster.Picks (paint)
open PortController (step)
open PortDispatchLedger (body)
open PortRosterPath (Linked)
open PortChart (addr)
open PortCopyWalk (make limit Complete Pinned finalBook)
variable {B₀ : Recipe .rect (2*l) (4*l+1)}
    {ret reject resume root : Nat} {front back pre more : Program} {pro : Cmd}



structure Crossing (t : Table) (u : Input F P) (reg : PortGauge.Trim.Region) (x y : Ctrl F P) : Prop where
  base : x.index (header t+1)≤y.index (header t+1)
  keep : ∀ i,extent t u+physical u.n≤i→i<reg.T→i≠control t u.n+13→i≠control t u.n+14→y.index i=x.index i

theorem Crossing.arena (f : Crossing t u reg x y)
    (legal : u.Legal) (ev : u.m%2=0)
    (r : Yard.Fenced t u root h.board reg)
    (ar : PortScanArena.Arena t u root x) :
    PortScanArena.Arena t u root y := by
  have floor : extent t u+physical u.n≤PortFreshBank.top t u := by
    unfold PortFreshBank.top PortFreshBank.base;omega
  have upper : PortFreshBank.top t u+1≤control t u.n := by
    have le:=legal.2.1
    have pos:=legal.1
    rw [PortFreshBank.top,PortFreshBank.base,PortFreshBank.available u ev,PortGauge.Reroll.controlEq,
      extent,positions,queueBase,PortChart.flags,archive,physical]
    unfold ParityPriceDigits.count
    unfold Input.n at le ⊢
    omega
  have right:=r.place.lower
  exact ⟨ar.above,Nat.le_trans ar.safe f.base,
    (f.keep _ floor (by omega) (by omega) (by omega)).trans ar.first,
    (f.keep _ (by omega) (by omega) (by omega) (by omega)).trans ar.last⟩

theorem Crossing.post (f : Crossing t u reg x y)
    (m : PortGauge.Trim.Anchor t u reg y z) : Crossing t u reg x z :=
  ⟨Nat.le_trans f.base m.base,fun i l r a b=>(m.keep i (by omega) r).trans (f.keep _ l r a b)⟩

theorem bankForPeel (ok : h.Contact sc u) (legal : u.Legal)
    (input : Prepared t u q₀ S v₀ s x r₀ q pool e) (desk : q.desk=h.front.desk)
    (perm : L.Perm (h.board.X++h.board.Y)) (feed : Feed t u h reg x L root) :
    ∃y z,Runs sc u (frontCmd t) x z (frontTime u.n L.length) ∧
      Axial t u h reg y L ∧ y.value=x.value ∧
      Seed.Classified t u q₀ S v₀ s y z (PortRoster.Picks.selected r₀ L) q pool e reg.A reg.J h ∧
      BankFrame t u reg x z := by
  obtain ⟨y,b,p,a,_,val,_,f⟩:=launchBank ok legal input desk perm feed
  obtain ⟨z,g,q,v⟩:=Seed.classifyBank ok p desk a.form perm a.data a.len
  rw [unchanged] at q
  exact ⟨y,z,b.seq g,a,val,q,⟨f.alloc.trans v,fun _ l r k=>(q.upper _ l).trans (f.keep _ l r k)⟩⟩

theorem cross (ok : h.Contact sc u)
    (sched : Schedule (lines u.m u.n) (physical u.n) v₀.log)
    (input : Prepared B₀.tab u q₀ S v₀ s x r₀ q pool sched.record) (desk : q.desk=h.front.desk)
    (none : sched.record.inside=[]) (empty : PortLedger.cuts sched.record.start=[])
    (unused : sched.exchange.rows.length=0)
    (legal : u.Legal) {c : Nat} (hc : PortCopyWalk.minimum B₀≤c) (deg : Nat)
    (site₀ : Linked B₀ ret front back reject resume
      (PortCopyWalk.after (make B₀) (boundary B₀.tab pre)) more)
    (pc : x.pc=addr pre)
    (free : Vacant (eval s) h.board.newGates) (perm : L.Perm (h.board.X++h.board.Y))
    (feed : Feed B₀.tab u h reg x L root) :
    ∃w y s₂ j pairs n,
      Complete B₀.tab u q₀ S v₀ s w (PortRoster.Picks.selected r₀ L) h reg.A reg.J s₂ j pairs resume y ∧
      PortGauge.Trim.Resident B₀.tab u h.board reg y ∧ Backup.Linked (physical u.n) reg y h.board ∧
      y.value=x.value ∧ Crossing B₀.tab u reg x y ∧
      Segment (PortController.step (PortDispatchLedger.body B₀ ret front back) sc u) x y n ∧
      n≤ceiling u.n+PortBill.cost (PortPrefix.diff
        (PortPrefix.spent u.n (finalBook u v₀ s s₂ h j pairs)) (PortPrefix.spent u.n v₀))
        (PortResidual.tariff B₀ c deg u.n) := by
  obtain ⟨w,z,p,a,val,d,bank⟩:=bankForPeel ok legal input desk perm feed
  obtain ⟨n₀,g,f⟩ := lead site₀ p pc
  have moved := d.relocate (addr (cutIn B₀.tab pre))
  have pin := a.pins
  have ord := a.place.order
  have sizes := a.place.lowerZone legal
  obtain ⟨y,s₂,j,pairs,n,out,⟨i,ar,at₀,still⟩,grow,go,pay⟩ :=
    PortCopyWalk.paidPinnedBank (pre:=cutIn B₀.tab pre) (A:=reg.A) (J:=reg.J)
      ok sched moved.input desk none empty unused legal hc deg site₀ rfl
      moved.form free moved.rows moved.cols moved.arrays
      (pin.move (fun _ l _=>moved.upper _ (by omega)))
  obtain ⟨m,k,e⟩:=PortGauge.Trim.port legal a moved.upper moved.val ar at₀ still
  unfold frontTime at f
  rw [Seed.walkLen ok perm] at f
  have cap := Seed.selectBound (Nat.lt_of_lt_of_le legal.1 legal.2.1) h.board.X.length
  unfold PortCopyWalk.slack at pay
  refine ⟨_,y,s₂,j,pairs,_,out,m,k,e.trans val,⟨Nat.le_trans (Nat.le_of_eq bank.alloc) grow,?_⟩,
    PortController.join g go,by omega⟩
  intro i low high b₁ b₂
  have base : archive B₀.tab u.n≤extent B₀.tab u := by unfold extent positions queueBase PortChart.flags;omega
  have smaller : positions B₀.tab u≤extent B₀.tab u := Nat.le_add_right _ _
  exact (still.keep _ low (by omega)).trans
    ((ar.preserve _ (by omega) (by omega) (by omega) b₁ (by omega)).trans (bank.keep i low high b₂))


#print axioms Crossing.arena
#print axioms Crossing.post
#print axioms bankForPeel
#print axioms cross
end Masks
end PortTwin
