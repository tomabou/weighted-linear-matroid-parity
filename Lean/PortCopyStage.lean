import PortCopyInput
/-! True instruction stream from a seeded copy deck through the extended
ungrouped visit list. The exchange receipt is transported, not recreated. -/
namespace PortCopyWalk
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortLedger (Record Valid Local history Outside UniqueIn names absorbed expanded created)
open PortTrace (slots rankSlot Schedule Ticket reservations)
open PortBill (lines physical)
open PortPrefix (Book Extends size Certified spent diff)
open PortPivotBook (held)
open PortTwin (ops Output)
open PortBirth (Grow)
open ParityPeelPass (Gate)
open ParityInstall (Tags)
open FiveStore (Store eval)
open FiveStoreBudget (tick adds)
open TensorBlocks (Table)
set_option maxHeartbeats 1000000
set_option maxRecDepth 4200
set_option linter.unusedSectionVars false

variable {F P : Type} {u : Input F P} {t : Table} {x y : Ctrl F P}
    {N M A J E k i j n d g : Nat} {ps : List (Gate Nat)} {p : Gate Nat}
    {a : Tags Nat} {m : Nat→Nat} {s s₁ s₂ : Store F} {l : Nat}
    {v : Book F P} {z : Record}
open PortChart.Exit (Harvest Books)
open PortChart (Labels Runs Cmd queueBase extent positions)
open PortWalkPath (Prepared)
open PortRoster (Roster)
open PortPivot (Bid)
open PortLedger (cuts)
open ForestLine.Executable (Proposal Shelf)
open BoardCalendar (Log)
open ParityLayout (dr dc)
variable [Field F] [DecidableEq F] [IntModule P] [DecidableEq P] [LE P] [DecidableLE P]
  [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {r : Roster} {h : Harvest F P} {sc : Scalars P} {S : Labels}
  {b : Bid} {q : Log F P} {xs : List Nat}
open PortCopyRoster (replay Window)
open PortCopyLedger (assign book)
open PortTwin (Site Built)
open PortRawPath (Resident Cut)
open StencilClipSpec (agrees)
open RollKernel (Recipe)
open PortGauge.Deck (Saved)

variable {w : Ctrl F P} {c deg : Nat}

open PortGauge.Reroll (control)
open PortGauge.Deck (key)
open PortCopyContact (Ready log)
open PortRoster.Roles (Wide)
open PortRoster (bounds regions)
open PeelArray (Block)
variable {L : List Nat}

open PortCopyLedger (book)
open StencilPort (header)
open RollRoute (reserve)

def make (B : Recipe .rect (2*l) (4*l+1)) :=
  PortCopyContact.cmd B ;;ₚ full B.tab

def bill (B : Recipe .rect (2*l) (4*l+1)) (n d j k : Nat) :=
  PortCopyContact.fee B n d j+salary n k d

structure Armed (t : Table) (u : Input F P) (b : Bid) (S : Labels)
    (v : Book F P) (s : Store F) (x : Ctrl F P) (r : Roster)
    (h : Harvest F P) (L : List Nat) (z : Record) : Prop where
  ok : Ready t u b S v s x r h z
  walkAt : (walk h L).Perm ((h.board.X++h.board.C)++(h.board.Y++h.board.T))
  data : Block x.index (queueBase t u) (walk h L)
  len : x.index 22=(walk h L).length
  fresh : ∃ p : Schedule (lines u.m u.n) (physical u.n) v.log,
    p.record=z ∧ p.exchange.rows.length=0

theorem Armed.relocate (a : Armed t u b S v s x r h L z) (pc : Nat) :
    Armed t u b S v s (jump x pc) r h L z := by
  have p:=a.ok
  have c:=p.resident
  have m:=c.banks.manifest
  have keep : Wide t u x (jump x pc):=⟨fun _ _ _=>rfl,rfl,rfl,rfl⟩
  exact ⟨⟨⟨⟨keep.tracks c.banks.tracked,keep.manifest m,c.banks.room⟩,c.buffer,c.old,c.empty,
    keep.layout c.layout,c.data,c.all⟩,p.installed,p.room,p.cut,p.only,p.workload,p.okay,p.nonempty⟩,
    a.walkAt,a.data,a.len,a.fresh⟩

structure Still (t : Table) (u : Input F P) (x y : Ctrl F P) (A : Nat) : Prop where
  alloc : A≤y.index (header t+1)
  keep : ∀i,extent t u+physical u.n≤i → i<A → y.index i=x.index i
  field : ∀i,reserve t≤i → i<A → y.field i=x.field i
  value : y.value=x.value

theorem stage (B : Recipe .rect (2*l) (4*l+1)) (ok : h.Contact sc u)
    (sched : Schedule (lines u.m u.n) (physical u.n) v.log)
    (input : Prepared B.tab u b S v s x r q xs sched.record) (desk : q.desk=h.front.desk)
    (none : sched.record.inside=[]) (empty : cuts sched.record.start=[])
    (unused : sched.exchange.rows.length=0)
    (site : Site B.tab u s M A J x h)
    (win : Window B.tab u M A J x h.board.newGates)
    (prior : Strip B.tab u x L M J h) :
    ∃ y s₂ j, Runs sc u (make B) x y (bill B u.n h.board.newGates.length j L.length) ∧
      Armed B.tab u b S (log v s h j) s₂ y (replay r h.board.newGates) h L
        (book sched.record h.board.newGates.length) ∧ Still B.tab u x y A := by
  obtain ⟨z,w,s₂,j,exec,out,f,_,ready,p,pe,fr⟩:=
    PortCopyContact.run B ok sched input desk none empty site win
  have words:=importStrip site win prior out f
  have fit:=Ready.bound ready prior.order
  obtain ⟨y,next,cur,len,raw,keep,field,vals⟩ := run sc words ready.resident fit
  have b₁:=bounds B.tab u
  have b₂:=(regions B.tab u).terminal
  have b₃:=(regions B.tab u).manifest
  have b₄:=(regions B.tab u).flags
  have b₅:=(regions B.tab u).labels
  have b₆:=(regions B.tab u).bitmap
  have offset : key B.tab u.n+2=PortChart.archive B.tab u.n:=b₂
  have m:=site.gap.hi
  have space:=win.high
  have high:=Nat.le_trans site.gap.top out.guard.alloc
  unfold physical at fit
  refine ⟨y,s₂,j,exec.seq next,⟨{ready with resident:=cur},order prior.order,raw,len,
    p,pe,by rw [fr,unused]⟩,?_,?_,?_,vals.trans (f.val.trans out.guard.value)⟩
  · rw [keep _ (by omega) (.inl (by omega)),f.keep _ (by omega) (.inl (by omega))]
    exact high
  · intro i lo hi
    unfold physical at lo
    change (L++extra h.board.newGates).length≤_ at fit
    exact (keep i (by omega) (.inr (by omega))).trans
      ((f.keep _ (by omega) (.inr (by omega))).trans
        (out.guard.keep _ (by omega) hi (.inr (by omega))))
  intro i a h
  rw [field,f.field]
  exact out.guard.field i a h

#print axioms Armed.relocate
#print axioms stage
end PortCopyWalk
